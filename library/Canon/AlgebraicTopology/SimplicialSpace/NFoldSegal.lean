import Canon.Geometry.Manifold.Bordism.Embedded
/-!
# Complete n-fold Segal spaces

n-fold Segal spaces and complete ones, levelwise weak homotopy equivalences of n-fold simplicial
spaces, (∞,n)-categories, and completions.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplexCategory unitInterval

namespace CategoryTheory.NFoldSimplicialObject

variable {n : ℕ}

/-- An n-fold Segal space: (1) for every direction `p` and all values `[k_j]` of the other
coordinates, `[m] ↦ X_{k_1,…,m,…,k_n}` is a Segal space; (2) for every `p` and `k_1,…,k_{p-1}`,
the (n-p)-fold simplicial space `X_{k_1,…,k_{p-1},0,•,…,•}` is essentially constant: each of the
degeneracy maps out of its level `(0,…,0)` is a weak homotopy equivalence.
See more: Lurie, Definition 2.1.37 (A1)–(A3), p. 33; unrolled; levels Delta-generated;
n = 0 vacuous (Lurie asks n > 0).
Also defined, informally or in another model (not compared):
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Preliminary
Definition 3.1.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.4.
See more: Lurie, Higher algebra, Remark 4.2.1.35 (statement completed on p. 512).
See more: Schommer-Pries, Invertible topological field theories, §1, p. 6, prose.
See more: Schommer-Pries, Invertible topological field theories, Definition 5.5.
See more: Teleman, Five lectures on topological field theory, Remark 4.3.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, p. 3, footnote 1.
Catalogue: qt-def-n-category-2. -/
def IsSegalSpace (X : NFoldSimplicialObject n DeltaGenerated.{u}) : Prop :=
  (∀ (p : Fin n) (k : Fin n → SimplexCategoryᵒᵖ), SimplicialObject.IsSegalSpace
    (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k j)) ⋙ X ⋙
      DeltaGenerated.deltaGeneratedToTop)) ∧
  ∀ (p : Fin n) (k l : Fin n → SimplexCategoryᵒᵖ), DeltaGenerated.weakHomotopyEquivalences
    ((Functor.pi' (fun j => if j < p then (Functor.const _).obj (k j) else if j = p then
          (Functor.const _).obj (op ⦋0⦌) else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j) ⋙ X).map
      (fun j => (const (l j).unop ⦋0⦌ 0).op : (fun _ => op ⦋0⦌) ⟶ l))

/-- A complete n-fold Segal space: an n-fold Segal space such that for every direction `p` and
all `k_1,…,k_{p-1}`, the Segal space `X_{k_1,…,k_{p-1},•,0,…,0}` is complete.
See more: Lurie, Definition 2.1.37 (A1)–(A5), pp. 33–34; unrolled; levels Delta-generated;
n = 0 vacuous.
Also named, informal or another model, not compared:
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms.
See more: Freed, The cobordism hypothesis, Definition 5.3, p. 23.
See more: Lurie, On the classification of topological field theories, Variant 1.3.7.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Preliminary
Definition 3.1.
See more: Lurie, Higher algebra, Remark 4.2.1.35 (statement completed on p. 512).
See more: Schommer-Pries, Invertible topological field theories, §1, p. 6, prose.
See more: Schommer-Pries, Invertible topological field theories.
See more: Teleman, Five lectures on topological field theory, Remark 4.3.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, p. 3, footnote 1.
Catalogue: qt-def-n-category-2. -/
def IsCompleteSegalSpace (X : NFoldSimplicialObject n DeltaGenerated.{u}) : Prop :=
  IsSegalSpace X ∧ ∀ (p : Fin n) (k : Fin n → SimplexCategoryᵒᵖ), SimplicialObject.IsComplete
    (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj
      (if j < p then k j else op ⦋0⦌)) ⋙ X ⋙ DeltaGenerated.deltaGeneratedToTop)

variable (n) in
/-- Levelwise weak homotopy equivalences of n-fold simplicial spaces; the localisation
`(levelwiseWeakEquivalences n).Localization` is the homotopy category `Ho` in which functors of
(∞,n)-categories are taken up to isomorphism.
See more: Lurie, On the classification of topological field theories, Notation 2.4.1.
Catalogue: qt-con-functor-n-category. -/
abbrev levelwiseWeakEquivalences : MorphismProperty (NFoldSimplicialObject n DeltaGenerated.{u}) :=
  DeltaGenerated.weakHomotopyEquivalences.functorCategory _

/-- A map `g : P → Q` of binary products of Delta-generated spaces lying over a weak homotopy
equivalence `f : X → Y` and the identity of `Z` is a weak homotopy equivalence. Ours: path
components and homotopy groups of a product are computed factorwise, cubes and paths being
Delta-generated.
See more: Lurie, On the classification of topological field theories, Notation 2.4.1.
Catalogue: qt-con-functor-n-category. -/
theorem ProdPlumbing.weakHomotopyEquivalences_of_isLimit {X Y Z P Q : DeltaGenerated.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Z} {fstQ : Q ⟶ Y} {sndQ : Q ⟶ Z}
    (hP : IsLimit (BinaryFan.mk fst snd)) (hQ : IsLimit (BinaryFan.mk fstQ sndQ)) (f : X ⟶ Y)
    (hf : DeltaGenerated.weakHomotopyEquivalences f) (g : P ⟶ Q)
    (h1 : ∀ p, fstQ.hom.hom (g.hom.hom p) = f.hom.hom (fst.hom.hom p))
    (h2 : ∀ p, sndQ.hom.hom (g.hom.hom p) = snd.hom.hom p) :
    DeltaGenerated.weakHomotopyEquivalences g := by
  have retract : ∀ {T : Type u} [TopologicalSpace T] {m : ℕ} (r : (Fin m → ℝ) → T),
      Continuous r → ∀ s : T → Fin m → ℝ, Continuous s → Function.LeftInverse r s →
        DeltaGeneratedSpace T := fun r hr s hs h =>
    (Topology.IsQuotientMap.of_comp hs hr (h.comp_eq_id ▸ Topology.IsQuotientMap.id)).isGeneratedBy
  have dgCube : ∀ N : ℕ, DeltaGeneratedSpace (ULift.{u} (I × (Fin N → I))) := fun N =>
    retract (m := N + 1) (fun v => ULift.up (Set.projIcc 0 1 zero_le_one (v 0),
      fun i => Set.projIcc 0 1 zero_le_one (v i.succ))) (by fun_prop)
      (fun p => Fin.cons (p.down.1 : ℝ) fun i => (p.down.2 i : ℝ)) (by fun_prop)
      (fun p => by simp only [Fin.cons_zero, Set.projIcc_val, Fin.cons_succ, Prod.mk.eta])
  have dgLoop : ∀ N : ℕ, DeltaGeneratedSpace (ULift.{u} (Fin N → I)) := fun N =>
    retract (m := N) (fun v => ULift.up fun i => Set.projIcc 0 1 zero_le_one (v i))
      (by fun_prop) (fun p i => (p.down i : ℝ)) (by fun_prop)
      (fun p => by simp only [Set.projIcc_val])
  have dgI : DeltaGeneratedSpace (ULift.{u} I) :=
    retract (m := 1) (fun v => ULift.up (Set.projIcc 0 1 zero_le_one (v 0))) (by fun_prop)
      (fun t _ => (t.down : ℝ)) (by fun_prop) (fun t => by simp only [Set.projIcc_val])
  have lift : ∀ {X Z P : DeltaGenerated.{u}} {fst : P ⟶ X} {snd : P ⟶ Z},
      IsLimit (BinaryFan.mk fst snd) → ∀ (T : Type u) [TopologicalSpace T]
      [DeltaGeneratedSpace T] (a : C(T, X)) (b : C(T, Z)),
      ∃ c : C(T, P), fst.hom.hom.comp c = a ∧ snd.hom.hom.comp c = b := by
    intro X Z P fst snd hP T _ _ a b
    obtain ⟨l, h1, h2⟩ := BinaryFan.IsLimit.lift' hP
      (ObjectProperty.homMk (TopCat.ofHom a) : DeltaGenerated.of T ⟶ X)
      (ObjectProperty.homMk (TopCat.ofHom b))
    exact ⟨l.hom.hom, congrArg (fun f => f.hom.hom) h1, congrArg (fun f => f.hom.hom) h2⟩
  have lift' : ∀ {X Z P : DeltaGenerated.{u}} {fst : P ⟶ X} {snd : P ⟶ Z},
      IsLimit (BinaryFan.mk fst snd) → ∀ (T : Type) [TopologicalSpace T]
      [DeltaGeneratedSpace (ULift.{u} T)] (a : C(T, X)) (b : C(T, Z)),
      ∃ c : C(T, P), ∀ t, fst.hom.hom (c t) = a t ∧ snd.hom.hom (c t) = b t := by
    intro X Z P fst snd hP T _ _ a b
    obtain ⟨c, h1, h2⟩ := lift hP (ULift.{u} T)
      (a.comp ⟨ULift.down, continuous_uliftDown⟩) (b.comp ⟨ULift.down, continuous_uliftDown⟩)
    exact ⟨c.comp ⟨ULift.up, continuous_uliftUp⟩, fun t =>
      ⟨DFunLike.congr_fun h1 (ULift.up t), DFunLike.congr_fun h2 (ULift.up t)⟩⟩
  have ext : ∀ {X Z P : DeltaGenerated.{u}} {fst : P ⟶ X} {snd : P ⟶ Z},
      IsLimit (BinaryFan.mk fst snd) → ∀ {p q : P}, fst.hom.hom p = fst.hom.hom q →
        snd.hom.hom p = snd.hom.hom q → p = q := by
    intro X Z P fst snd hP p q h1 h2
    have := BinaryFan.IsLimit.hom_ext hP
      (f := (ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{u+1} p)) :
        DeltaGenerated.of PUnit.{u+1} ⟶ P))
      (g := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ q)))
      (by ext; exact h1) (by ext; exact h2)
    exact congrArg (fun f => f.hom.hom PUnit.unit) this
  have joined : ∀ {X Z P : DeltaGenerated.{u}} {fst : P ⟶ X} {snd : P ⟶ Z},
      IsLimit (BinaryFan.mk fst snd) → ∀ {p q : P}, Joined (fst.hom.hom p) (fst.hom.hom q) →
        Joined (snd.hom.hom p) (snd.hom.hom q) → Joined p q := by
    intro X Z P fst snd hP p q h1 h2
    obtain ⟨γ1⟩ := h1
    obtain ⟨γ2⟩ := h2
    obtain ⟨c, hc⟩ := lift' hP I γ1.toContinuousMap γ2.toContinuousMap
    exact ⟨{ toContinuousMap := c
             source' := ext hP ((hc 0).1.trans γ1.source) ((hc 0).2.trans γ2.source)
             target' := ext hP ((hc 1).1.trans γ1.target) ((hc 1).2.trans γ2.target) }⟩
  have htpy : ∀ {X Z P : DeltaGenerated.{u}} {fst : P ⟶ X} {snd : P ⟶ Z},
      IsLimit (BinaryFan.mk fst snd) → ∀ {N : ℕ} {S : Set (Fin N → I)} {a b : C(Fin N → I, P)},
      (fst.hom.hom.comp a).HomotopicRel (fst.hom.hom.comp b) S →
      (snd.hom.hom.comp a).HomotopicRel (snd.hom.hom.comp b) S → a.HomotopicRel b S := by
    intro X Z P fst snd hP N S a b h1 h2
    obtain ⟨F1⟩ := h1
    obtain ⟨F2⟩ := h2
    obtain ⟨c, hc⟩ := lift' hP (I × (Fin N → I)) F1.toContinuousMap F2.toContinuousMap
    exact ⟨{
      toFun := c
      continuous_toFun := c.continuous
      map_zero_left := fun y => ext hP ((hc (0, y)).1.trans (F1.apply_zero y))
        ((hc (0, y)).2.trans (F2.apply_zero y))
      map_one_left := fun y => ext hP ((hc (1, y)).1.trans (F1.apply_one y))
        ((hc (1, y)).2.trans (F2.apply_one y))
      prop' := fun t y hy => ext hP ((hc (t, y)).1.trans (F1.eq_fst t hy))
        ((hc (t, y)).2.trans (F2.eq_fst t hy)) }⟩
  have e1 : fstQ.hom.hom.comp g.hom.hom = f.hom.hom.comp fst.hom.hom := ContinuousMap.ext h1
  have e2 : sndQ.hom.hom.comp g.hom.hom = snd.hom.hom := ContinuousMap.ext h2
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n p => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a using ZerothHomotopy.rec with | mk p => ?_
    induction b using ZerothHomotopy.rec with | mk q => ?_
    have hj : Joined (g.hom.hom p) (g.hom.hom q) := _root_.Quotient.exact h
    have hx : ZerothHomotopy.mk (f.hom.hom (fst.hom.hom p)) =
        ZerothHomotopy.mk (f.hom.hom (fst.hom.hom q)) := by
      rw [← h1, ← h1]
      exact _root_.Quotient.sound (hj.map fstQ.hom.hom.continuous)
    have hx' := hf.1.1 (a₁ := ZerothHomotopy.mk (fst.hom.hom p))
      (a₂ := ZerothHomotopy.mk (fst.hom.hom q)) hx
    have hz : Joined (snd.hom.hom p) (snd.hom.hom q) := by
      rw [← h2, ← h2]
      exact hj.map sndQ.hom.hom.continuous
    exact _root_.Quotient.sound (joined hP (_root_.Quotient.exact hx') hz)
  · induction b using ZerothHomotopy.rec with | mk q => ?_
    obtain ⟨a, ha⟩ := hf.1.2 (ZerothHomotopy.mk (fstQ.hom.hom q))
    induction a using ZerothHomotopy.rec with | mk x => ?_
    obtain ⟨c, hc1, hc2⟩ := lift hP PUnit.{u+1} (ContinuousMap.const _ x)
      (ContinuousMap.const _ (sndQ.hom.hom q))
    have hx : fst.hom.hom (c PUnit.unit) = x := DFunLike.congr_fun hc1 PUnit.unit
    have hz : snd.hom.hom (c PUnit.unit) = sndQ.hom.hom q := DFunLike.congr_fun hc2 PUnit.unit
    refine ⟨ZerothHomotopy.mk (c PUnit.unit), _root_.Quotient.sound (joined hQ ?_ ?_)⟩
    · rw [h1, hx]
      exact _root_.Quotient.exact ha
    · rw [h2, hz]
  · induction a using Quotient.inductionOn with | h β => ?_
    induction b using Quotient.inductionOn with | h β' => ?_
    have hH : (g.hom.hom.comp β.1).HomotopicRel (g.hom.hom.comp β'.1) (Cube.boundary (Fin n)) :=
      _root_.Quotient.exact h
    have hb : ∀ (β : GenLoop (Fin n) P p), ∀ y ∈ Cube.boundary (Fin n),
        (fst.hom.hom.comp β.1) y = fst.hom.hom p := fun β y hy => by
      simp only [ContinuousMap.comp_apply, GenLoop.coe_coe, GenLoop.boundary β y hy]
    let α : GenLoop (Fin n) X (fst.hom.hom p) := ⟨fst.hom.hom.comp β.1, hb β⟩
    let α' : GenLoop (Fin n) X (fst.hom.hom p) := ⟨fst.hom.hom.comp β'.1, hb β'⟩
    have hY := hH.comp_continuousMap fstQ.hom.hom
    rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, e1,
      ContinuousMap.comp_assoc, ContinuousMap.comp_assoc] at hY
    have hX := (hf.2 n (fst.hom.hom p)).1 (a₁ := ⟦α⟧) (a₂ := ⟦α'⟧) (_root_.Quotient.sound hY)
    have hZ := hH.comp_continuousMap sndQ.hom.hom
    rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, e2] at hZ
    exact _root_.Quotient.sound (htpy hP (_root_.Quotient.exact hX) hZ)
  · induction b using Quotient.inductionOn with | h γ => ?_
    let γ1 : GenLoop (Fin n) Y (f.hom.hom (fst.hom.hom p)) :=
      ⟨fstQ.hom.hom.comp γ.1, fun y hy => by
        simp only [ContinuousMap.comp_apply, GenLoop.coe_coe, GenLoop.boundary γ y hy, h1]⟩
    obtain ⟨a, ha⟩ := (hf.2 n (fst.hom.hom p)).2 ⟦γ1⟧
    induction a using Quotient.inductionOn with | h α => ?_
    have hα : (f.hom.hom.comp α.1).HomotopicRel (fstQ.hom.hom.comp γ.1)
        (Cube.boundary (Fin n)) := _root_.Quotient.exact ha
    obtain ⟨c, hc⟩ := lift' hP (Fin n → I) α.1 (sndQ.hom.hom.comp γ.1)
    have hcb : ∀ y ∈ Cube.boundary (Fin n), c y = p := fun y hy => ext hP
      ((hc y).1.trans (GenLoop.boundary α y hy))
      ((hc y).2.trans (by
        simp only [ContinuousMap.comp_apply, GenLoop.coe_coe, GenLoop.boundary γ y hy, h2]))
    refine ⟨⟦⟨c, hcb⟩⟧, _root_.Quotient.sound (htpy hQ ?_ ?_)⟩
    · have : fstQ.hom.hom.comp (g.hom.hom.comp c) = f.hom.hom.comp α.1 := by
        ext y
        simp only [ContinuousMap.comp_apply, h1, (hc y).1, GenLoop.coe_coe]
      exact this ▸ hα
    · have : sndQ.hom.hom.comp (g.hom.hom.comp c) = sndQ.hom.hom.comp γ.1 := by
        ext y
        simp only [ContinuousMap.comp_apply, h2, (hc y).2, GenLoop.coe_coe]
      exact this ▸ ContinuousMap.HomotopicRel.refl _

/-- A retract of `ℝᵐ` is Delta-generated. Ours.
See more: Lurie, On the classification of topological field theories, Convention 1.3.10.
Catalogue: qt-not-spaces-regarded-as-0-categories-convention. -/
theorem ConstPlumbing.deltaGeneratedSpace_of_retract {T : Type} [TopologicalSpace T] {m : ℕ}
    (r : (Fin m → ℝ) → T) (hr : Continuous r) (s : T → Fin m → ℝ) (hs : Continuous s)
    (h : Function.LeftInverse r s) : DeltaGeneratedSpace T :=
  (Topology.IsQuotientMap.of_comp hs hr (h.comp_eq_id ▸ Topology.IsQuotientMap.id)).isGeneratedBy

/-- The interval `I` is Delta-generated. Ours.
See more: Lurie, On the classification of topological field theories, Convention 1.3.10.
Catalogue: qt-not-spaces-regarded-as-0-categories-convention. -/
theorem ConstPlumbing.deltaGeneratedSpace_I : DeltaGeneratedSpace I :=
  ConstPlumbing.deltaGeneratedSpace_of_retract (m := 1)
    (fun v => Set.projIcc 0 1 zero_le_one (v 0)) (by fun_prop)
    (fun t _ => (t : ℝ)) (by fun_prop) (fun t => by simp only [Set.projIcc_val])

/-- The identity of a Delta-generated space is a weak homotopy equivalence. Ours.
See more: Lurie, On the classification of topological field theories, Convention 1.3.10.
Catalogue: qt-not-spaces-regarded-as-0-categories-convention. -/
theorem ConstPlumbing.weakHomotopyEquivalences_id (Y : DeltaGenerated.{u}) :
    DeltaGenerated.weakHomotopyEquivalences (𝟙 Y) := by
  refine ⟨⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩, fun N x => ⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩⟩
  · induction a using ZerothHomotopy.rec with | mk p => ?_
    induction b using ZerothHomotopy.rec with | mk q => ?_
    exact h
  · induction b using ZerothHomotopy.rec with | mk q => ?_
    rfl
  · induction a using Quotient.inductionOn with | h β => ?_
    induction b using Quotient.inductionOn with | h β' => ?_
    exact h
  · induction b using Quotient.inductionOn with | h γ => ?_
    rfl

/-- The product `w × 𝟙_C` of a levelwise weak homotopy equivalence `w` with an identity is a
levelwise weak homotopy equivalence; ours: products of n-fold simplicial spaces are levelwise.
See more: Lurie, On the classification of topological field theories, Notation 2.4.1.
Catalogue: qt-con-functor-n-category. -/
theorem levelwiseWeakEquivalences_prod_map_id (C : NFoldSimplicialObject n DeltaGenerated.{u})
    {E E' : NFoldSimplicialObject n DeltaGenerated.{u}} (w : E' ⟶ E)
    (hw : levelwiseWeakEquivalences n w) :
    levelwiseWeakEquivalences n (Limits.prod.map w (𝟙 C)) := by
  intro k
  have lim : ∀ A : NFoldSimplicialObject n DeltaGenerated.{u},
      IsLimit (BinaryFan.mk ((Limits.prod.fst : Limits.prod A C ⟶ A).app k)
        ((Limits.prod.snd : Limits.prod A C ⟶ C).app k)) := fun A =>
    (isLimitMapConeBinaryFanEquiv ((evaluation _ _).obj k) _ _)
      (isLimitOfPreserves ((evaluation _ _).obj k) (prodIsProd A C))
  refine ProdPlumbing.weakHomotopyEquivalences_of_isLimit (lim E') (lim E) (w.app k) (hw k)
    ((Limits.prod.map w (𝟙 C)).app k) (fun p => ?_) (fun p => ?_)
  · exact congrArg (fun t => (t.app k).hom.hom p) (Limits.prod.map_fst w (𝟙 C))
  · exact (congrArg (fun t => (t.app k).hom.hom p) (Limits.prod.map_snd w (𝟙 C))).trans rfl

end CategoryTheory.NFoldSimplicialObject

namespace CategoryTheory

/-- An (∞,n)-category: a complete n-fold Segal space; functors are maps of n-fold simplicial
spaces (the full subcategory).
See more: Lurie, Definition 2.1.38, p. 34, over Definition 2.1.37 (A1)–(A5); unrolled; levels
Delta-generated; n = 0 vacuous.
Also named, informal or another model, not compared:
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms.
See more: Freed, The cobordism hypothesis, Definition 5.3, p. 23.
See more: Lurie, On the classification of topological field theories, Variant 1.3.7.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Preliminary
Definition 3.1.
See more: Lurie, Higher algebra, Remark 4.2.1.35 (statement completed on p. 512).
See more: Schommer-Pries, Invertible topological field theories, §1, p. 6, prose.
See more: Schommer-Pries, Invertible topological field theories.
See more: Teleman, Five lectures on topological field theory, Remark 4.3.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, p. 3, footnote 1.
Catalogue: qt-def-n-category-2. -/
abbrev InftyNCategory (n : ℕ) :=
  ObjectProperty.FullSubcategory (NFoldSimplicialObject.IsCompleteSegalSpace.{u} (n := n))

namespace InftyNCategory

open NFoldSimplicialObject

variable {n : ℕ}

/-- Auxiliary: a space `X` regarded as an (∞,0)-category: the 0-fold simplicial space with value
`X`; Definition 1.3.9 (p. 16) for `n = 0`.
Regime: X is Delta-generated, narrower than the print's ⸢topological spaces X⸣ (p. 17); an
arbitrary space enters through TopCat.toDeltaGenerated.
See more: Lurie, On the classification of topological field theories, Convention 1.3.10
(auxiliary; only the case `n = 0`).
Catalogue: qt-not-spaces-regarded-as-0-categories-convention. -/
def ofSpace (X : DeltaGenerated.{u}) : InftyNCategory.{u} 0 :=
  ⟨(Functor.const _).obj X,
    And.intro (And.intro (fun p => p.elim0) (fun p => p.elim0)) (fun p => p.elim0)⟩

end InftyNCategory

end CategoryTheory

namespace CategoryTheory.NFoldSimplicialObject

variable {n : ℕ}

/-- A completion of an n-fold simplicial space `X`: an (∞,n)-category `X̂` with `X → X̂` such that
every map from `X` to an (∞,n)-category factors uniquely through it in `Ho`. Completing only the
indices after the `m`-th gives the m-hybrid completion, `HybridCompletion`, each of whose slices in
those indices is a `Completion` in this sense.

See more: calaque-scheimbauer-infinity-n-cobordisms p.16
See more: calaque-scheimbauer-infinity-n-cobordisms p.16
See more: Lurie, On the classification of topological field theories, Remark 2.1.40.
Catalogue: qt-def-completion-of-an-n-fold-segal-space. -/
structure Completion (X : NFoldSimplicialObject n DeltaGenerated.{u}) where
  /-- The complete n-fold Segal space `X̂`. -/
  obj : InftyNCategory.{u} n
  /-- The completion map `X → X̂`. -/
  map : X ⟶ obj.obj
  /-- Precomposition with `X → X̂` is a bijection `Ho(X̂, D) ≃ Ho(X, D)` for every `D`. -/
  bijective : ∀ D : InftyNCategory.{u} n, Function.Bijective
    fun g : (levelwiseWeakEquivalences n).Q.obj obj.obj ⟶
        (levelwiseWeakEquivalences n).Q.obj D.obj =>
      (levelwiseWeakEquivalences n).Q.map map ≫ g

end CategoryTheory.NFoldSimplicialObject
