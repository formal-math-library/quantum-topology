import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.HigherCat.NFold.Sanity
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ArrowOverInterval
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.CochainNerve
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ComponentsInvariant
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ContractibleNerve
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.PreorderNerve
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.TwoCellCompletion
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.Topology.HomotopyGroupTrivial
import Canon.Topology.Category.DeltaGenerated.Quillen.TwoOfThree
import Mathlib.CategoryTheory.Localization.StructuredArrow

/-!
# Tests for n-fold Segal spaces and their completions

* Complete 0-fold Segal spaces are spaces, and for `n = 1` the conditions are those on one
  simplicial space.  For simplicial sets with discrete levels they are those of
  `HigherCat.IsNFoldSegal` and `HigherCat.IsCompleteNFoldSegal`.
* Examples are the point in any number of directions, nerves of partial orders, and the 2-fold nerve
  of a 2-category with an invertible 2-cell.
* Each part of the definitions has a diagram that fails it alone: a horn, the cochains of the
  simplices, a diagram that is not globular, a 2-fold Segal space that is not complete.
* Levelwise weak homotopy equivalences: two out of three, equivalences that are no isomorphisms, and
  maps that are equivalences on some levels only.
* Completions are unique in the homotopy category.  The point is a completion of the nerve of a
  preorder exactly when any two elements are related; the completion of the 2-category with an
  invertible 2-cell is the category `[1]`.
-/

open CategoryTheory Limits Opposite Simplicial SimplexCategory unitInterval Topology

namespace NFoldSegalSanity

/-- The test spaces `ℝⁿ` of the Delta-generated topology. -/
abbrev D : ℕ → Type := fun n => Fin n → ℝ

/-- Identities are weak homotopy equivalences. -/
theorem weq_id (X : DeltaGenerated.{0}) : DeltaGenerated.weakHomotopyEquivalences (𝟙 X) := by
  refine ⟨⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩, fun n x => ⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩⟩
  · induction a
    induction b
    exact h
  · induction b
    rfl
  · revert h
    exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun _ _ h => h
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) b
      fun _ => rfl

/-- The unit interval is path connected. -/
theorem pathConnectedSpace_unitInterval : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)

/-- A bijection onto a space in which every path is constant is a weak equivalence. -/
theorem weq_of_bijective {A B : DeltaGenerated.{0}} (f : A ⟶ B)
    (hB : ∀ a b : B, Joined a b → a = b) (hf : Function.Bijective f.hom.hom) :
    DeltaGenerated.weakHomotopyEquivalences f := by
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => ?_
    induction b with | mk b => ?_
    exact congrArg _ (hf.1 (hB _ _ (Quotient.exact h)))
  · induction b with | mk b => ?_
    obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨.mk a, rfl⟩
  · induction a using Quotient.inductionOn' with | h p => ?_
    induction b using Quotient.inductionOn' with | h q => ?_
    obtain ⟨H⟩ := Quotient.exact h
    have hpq : p = q := Subtype.ext (ContinuousMap.ext fun c => hf.1 (hB _ _
      ⟨⟨⟨fun t => H (t, c), by fun_prop⟩, H.apply_zero c, H.apply_one c⟩⟩))
    rw [hpq]
  · induction b using Quotient.inductionOn' with | h q => ?_
    let c₀ : Fin n → I := fun _ => 0
    have : PathConnectedSpace I := pathConnectedSpace_unitInterval
    have hq : ∀ c, q c = q c₀ := fun c => hB _ _
      ((PathConnectedSpace.joined c c₀).map q.1.continuous)
    obtain ⟨a, ha⟩ := hf.2 (q c₀)
    refine ⟨Quotient.mk' ⟨ContinuousMap.const _ a, fun t ht => hf.1 ?_⟩, ?_⟩
    · exact ha.trans ((hq t).symm.trans (q.2 t ht))
    · refine congrArg (Quotient.mk' (s := GenLoop.Homotopic.setoid (Fin n) (f.hom.hom x)))
        (Subtype.ext (ContinuousMap.ext fun c => ?_))
      exact ha.trans (hq c).symm

/-- A map between one-point spaces is a weak homotopy equivalence. -/
theorem weq_of_subsingleton {A B : DeltaGenerated.{0}} (f : A ⟶ B) (hA : ∀ a b : A, a = b)
    (hB : ∀ a b : B, a = b) (a : A) : DeltaGenerated.weakHomotopyEquivalences f :=
  weq_of_bijective f (fun a b _ => hB a b) ⟨fun x y _ => hA x y, fun _ => ⟨a, hB _ _⟩⟩

/-- A weak equivalence onto a space in which every path is constant is surjective. -/
theorem surjective_of_weq {A B : DeltaGenerated.{0}} (f : A ⟶ B)
    (hB : ∀ a b : B, Joined a b → a = b) (hf : DeltaGenerated.weakHomotopyEquivalences f) :
    Function.Surjective f.hom.hom := fun b => by
  obtain ⟨c, hc⟩ := hf.1.2 (.mk b)
  induction c with | mk a => ?_
  exact ⟨a, hB _ _ (Quotient.exact hc)⟩

/-- In the Delta-generated coreflection of a discrete space every path is constant. -/
theorem eq_of_joined_discrete {Y : Type}
    (a b : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Y)) (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  have := PreconnectedSpace.constant (Y := TopCat.discrete.obj Y) (α := I) inferInstance
    ((DeltaGenerated.coreflectorAdjunction.counit.app (TopCat.discrete.obj Y)).hom.comp
      γ.toContinuousMap).continuous (x := 0) (y := 1)
  simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, γ.source, γ.target] at this
  exact this

/-- The class `[f] ∈ π₀ Map(x, y)` of an edge with endpoints `(x, y)`. -/
def cls (X : SimplicialObject TopCat.{0}) (f : X _⦋1⦌) {x y : X _⦋0⦌}
    (h : (X.δ 1 f, X.δ 0 f) = (x, y)) : ZerothHomotopy (X.MappingSpace x y) :=
  ZerothHomotopy.mk (ContinuousMap.toHomotopyPullback ((X.δ 1).hom.prodMk (X.δ 0).hom)
    (ContinuousMap.const PUnit (x, y)) ⟨(f, PUnit.unit), h⟩)

/-- Every 2-simplex witnesses the composite of its faces. -/
theorem composes_of_faces (X : SimplicialObject TopCat.{0}) (s : X _⦋2⦌) {x y z : X _⦋0⦌}
    {a : ZerothHomotopy (X.MappingSpace x y)} {b : ZerothHomotopy (X.MappingSpace y z)}
    {c : ZerothHomotopy (X.MappingSpace x z)} (ha : X.IsClassOf (X.δ 2 s) a)
    (hb : X.IsClassOf (X.δ 0 s) b) (hc : X.IsClassOf (X.δ 1 s) c) : X.Composes a b c := by
  obtain ⟨h₁, rfl⟩ := ha
  obtain ⟨h₂, rfl⟩ := hb
  obtain ⟨h₃, rfl⟩ := hc
  exact ⟨s, ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 2 s, PUnit.unit), h₁⟩,
    ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 0 s, PUnit.unit), h₂⟩,
    ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 1 s, PUnit.unit), h₃⟩, rfl, rfl, rfl,
    fun _ => ⟨(congrArg Prod.fst h₁).trans (congrArg Prod.fst h₃).symm,
      (congrArg Prod.snd h₁).trans (congrArg Prod.fst h₂).symm,
      (congrArg Prod.snd h₂).trans (congrArg Prod.snd h₃).symm⟩, rfl, rfl, rfl⟩

/-- Identities `s₀ x` are invertible in every simplicial space. -/
theorem isInvertible_σ (X : SimplicialObject TopCat.{0}) (x : X _⦋0⦌) :
    X.IsInvertible (X.σ 0 x) := by
  have h₀ : X.δ 0 (X.σ 0 x) = x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_self (n := 0) (i := 0)) x
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have h₁ : X.δ 1 (X.σ 0 x) = x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_succ (n := 0) (i := 0)) x
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have k₀ : X.δ 0 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_self (n := 1) (i := 0)) (X.σ 0 x)
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have k₁ : X.δ 1 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_succ (n := 1) (i := 0)) (X.σ 0 x)
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have k₂ : X.δ 2 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    have := ConcreteCategory.congr_hom
      (X.δ_comp_σ_of_gt (n := 0) (i := 1) (j := 0) (by decide)) (X.σ 0 x)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h₁] at this
    exact this
  have hx : (X.δ 1 (X.σ 0 x), X.δ 0 (X.σ 0 x)) = (x, x) := Prod.ext h₁ h₀
  have ha : X.IsClassOf (X.σ 0 x) (cls X _ hx) := ⟨hx, rfl⟩
  have hc : X.Composes (cls X _ hx) (cls X _ hx) (cls X _ hx) :=
    composes_of_faces X _ (by rw [k₂]; exact ha) (by rw [k₀]; exact ha) (by rw [k₁]; exact ha)
  exact ⟨x, x, _, _, _, _, ha, ha, ha, hc, hc⟩

/-- In a simplicial space with a point `x` and one-point `X₁`, every edge is invertible. -/
theorem isInvertible_of_subsingleton (X : SimplicialObject TopCat.{0}) (x : X _⦋0⦌)
    (h : ∀ a b : X _⦋1⦌, a = b) (f : X _⦋1⦌) : X.IsInvertible f :=
  h (X.σ 0 x) f ▸ isInvertible_σ X x

/-- The one-point space. -/
abbrev pt : DeltaGenerated.{0} := DeltaGenerated.of PUnit.{1}

/-- The constant n-fold simplicial space at a point. -/
abbrev ptN (n : ℕ) : NFoldSimplicialObject n DeltaGenerated.{0} := (Functor.const _).obj pt

/-- The unique map to the point. -/
def toPt {n : ℕ} (A : NFoldSimplicialObject n DeltaGenerated.{0}) : A ⟶ ptN n where
  app _ := ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩)
  naturality _ _ _ := rfl

/-- Maps into the point are equal. -/
theorem eq_toPt {n : ℕ} {A : NFoldSimplicialObject n DeltaGenerated.{0}} (f g : A ⟶ ptN n) :
    f = g := by
  ext
  rfl

/-- For `n = 1` every slice functor is the identity coordinate. -/
theorem pi'_one (p : Fin 1) (k : Fin 1 → SimplexCategoryᵒᵖ) :
    (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k j)) :
      SimplexCategoryᵒᵖ ⥤ (Fin 1 → SimplexCategoryᵒᵖ)) = Functor.pi' (fun _ => 𝟭 _) := by
  congr 1
  funext j
  rw [if_pos (Subsingleton.elim j p)]

/-- For `n = 1` the globularity condition holds (the 0-fold space `X_0`). -/
theorem glob_one (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) (p : Fin 1)
    (k : Fin 1 → SimplexCategoryᵒᵖ) : ∀ l, DeltaGenerated.weakHomotopyEquivalences
      ((Functor.pi' (fun j => if j < p then (Functor.const _).obj (k j) else if j = p then
        (Functor.const _).obj (op ⦋0⦌) else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j) ⋙ X).map
        (fun j => (const (l j).unop ⦋0⦌ 0).op : (fun _ => op ⦋0⦌) ⟶ l)) := by
  have hG : (fun j : Fin 1 => if j < p then (Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj (k j)
      else if j = p then (Functor.const _).obj (op ⦋0⦌)
      else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j) = fun _ => (Functor.const _).obj (op ⦋0⦌) := by
    funext j
    rw [if_neg (by rw [Subsingleton.elim j p]; exact lt_irrefl p), if_pos (Subsingleton.elim j p)]
  rw [hG]
  intro k'
  show DeltaGenerated.weakHomotopyEquivalences (X.map (𝟙 (fun _ => op ⦋0⦌)))
  rw [X.map_id]
  exact weq_id _

/-- Degenerate ((∞,0)-categories are spaces): every 0-fold simplicial space is a complete
0-fold Segal space. -/
theorem isCompleteSegalSpace_zero (X : NFoldSimplicialObject 0 DeltaGenerated.{0}) :
    NFoldSimplicialObject.IsCompleteSegalSpace X :=
  And.intro (And.intro (fun p => p.elim0) (fun p => p.elim0)) (fun p => p.elim0)

/-- Agreement (for `n = 1` an n-fold Segal space is a Segal space): a 1-fold simplicial
space is a 1-fold Segal space iff the simplicial space is a Segal space. -/
theorem isSegalSpace_one_iff (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) :
    NFoldSimplicialObject.IsSegalSpace X ↔ SimplicialObject.IsSegalSpace
      (Functor.pi' (fun _ => 𝟭 _) ⋙ X ⋙ DeltaGenerated.deltaGeneratedToTop) := by
  unfold NFoldSimplicialObject.IsSegalSpace
  simp only [pi'_one]
  exact ⟨fun h => h.1 0 (fun _ => op ⦋0⦌), fun h => ⟨fun _ _ => h, glob_one X⟩⟩

/-- Agreement (for `n = 1` this recovers complete Segal spaces, Definition 2.1.23). -/
theorem isCompleteSegalSpace_one_iff (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) :
    NFoldSimplicialObject.IsCompleteSegalSpace X ↔ SimplicialObject.IsCompleteSegalSpace
      (Functor.pi' (fun _ => 𝟭 _) ⋙ X ⋙ DeltaGenerated.deltaGeneratedToTop) := by
  unfold NFoldSimplicialObject.IsCompleteSegalSpace SimplicialObject.IsCompleteSegalSpace
  rw [isSegalSpace_one_iff]
  simp only [pi'_one]
  exact ⟨fun h => ⟨h.1, h.2 0 (fun _ => op ⦋0⦌)⟩, fun h => ⟨h.1, fun _ _ => h.2⟩⟩

/-- Agreement: the (∞,1)-categories are exactly the complete Segal spaces. -/
theorem exists_inftyOneCategory_iff (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) :
    (∃ C : InftyNCategory.{0} 1, C.obj = X) ↔ SimplicialObject.IsCompleteSegalSpace
      (Functor.pi' (fun _ => 𝟭 _) ⋙ X ⋙ DeltaGenerated.deltaGeneratedToTop) := by
  constructor
  · rintro ⟨C, rfl⟩
    exact (isCompleteSegalSpace_one_iff _).1 C.property
  · intro h
    exact ⟨⟨X, (isCompleteSegalSpace_one_iff X).2 h⟩, rfl⟩

/-- The point is an (∞,n)-category for every `n` (the terminal one). -/
theorem isCompleteSegalSpace_ptN (n : ℕ) : NFoldSimplicialObject.IsCompleteSegalSpace (ptN n) := by
  unfold NFoldSimplicialObject.IsCompleteSegalSpace NFoldSimplicialObject.IsSegalSpace
  refine ⟨⟨fun p k m => ?_, fun p k k' => ?_⟩, fun p k => ⟨fun x => ?_, ?_⟩⟩
  · exact weq_of_subsingleton _ (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
      (fun a b => Subtype.ext (Prod.ext (funext fun _ => Subsingleton.elim (α := PUnit) _ _)
        (funext fun _ => ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)))
      PUnit.unit
  · exact weq_id pt
  · exact isInvertible_σ _ x
  · exact weq_of_subsingleton _ (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
      (fun a b => Subtype.ext (Subsingleton.elim (α := PUnit) _ _)) PUnit.unit

/-- The point as an (∞,n)-category. -/
abbrev ptCat (n : ℕ) : InftyNCategory.{0} n := ⟨ptN n, isCompleteSegalSpace_ptN n⟩

/-- The nerve of `[1] = {0 < 1}`. -/
abbrev intervalSS : SimplexCategoryᵒᵖ ⥤ Type :=
  { obj := fun k => Fin (k.unop.len + 1) →o Fin 2
    map := fun f => TypeCat.ofHom fun v => v.comp f.unop.toOrderHom
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- The 2-fold simplicial space `X_{k,l} = N([1])_l` (discrete), nonconstant in the
second direction already at `k = 0`. -/
abbrev vertical : NFoldSimplicialObject 2 DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 1 ⋙ intervalSS ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- Non-instance (globularity): `X_{k,l} = N([1])_l` is Segal in each direction but not a 2-fold
Segal space, because `X_{0,•} = N([1])` is not essentially constant (`X_{0,0} → X_{0,1}` misses
the edge `0 → 1`). -/
theorem not_isSegalSpace_vertical : ¬ NFoldSimplicialObject.IsSegalSpace vertical := by
  intro h
  have hw := h.2 0 (fun _ => op ⦋0⦌) (fun _ => op ⦋1⦌)
  have hs := surjective_of_weq _ (fun a b hab => eq_of_joined_discrete a b hab) hw
  obtain ⟨a, ha⟩ := hs (OrderHom.id : Fin 2 →o Fin 2)
  have h₀ : (show Fin 1 →o Fin 2 from a) 0 = 0 := congrArg (fun z : Fin 2 →o Fin 2 => z 0) ha
  have h₁ : (show Fin 1 →o Fin 2 from a) 0 = 1 := congrArg (fun z : Fin 2 →o Fin 2 => z 1) ha
  exact absurd (h₀.symm.trans h₁) (by decide)

/-- Characterisation: every (∞,0)-category is (isomorphic to) the space it consists of. -/
theorem nonempty_iso_ofSpace (C : InftyNCategory.{0} 0) :
    Nonempty (C ≅ InftyNCategory.ofSpace (C.obj.obj fun i => i.elim0)) := by
  refine ⟨ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun k => eqToIso (congrArg C.obj.obj (funext fun i => i.elim0))) ?_)⟩
  intro k k' φ
  obtain rfl : k = k' := funext fun i => i.elim0
  obtain rfl : φ = 𝟙 k := funext fun i => i.elim0
  simp

/-- Spaces regarded as (∞,0)-categories are equivalent exactly when they are
homeomorphic (the convention loses nothing). -/
theorem nonempty_ofSpace_iso_iff (X Y : DeltaGenerated.{0}) :
    Nonempty (InftyNCategory.ofSpace X ≅ InftyNCategory.ofSpace Y) ↔ Nonempty (X ≅ Y) :=
  ⟨fun ⟨e⟩ => ⟨((ObjectProperty.ι _).mapIso e).app fun i => i.elim0⟩,
    fun ⟨e⟩ => ⟨ObjectProperty.isoMk _ ((Functor.const _).mapIso e)⟩⟩

/-- The discrete nerve of `[1]` as a 1-fold simplicial space. -/
abbrev nerveOne : NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ intervalSS ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- `nerveOne` read as a simplicial space in `TopCat`. -/
abbrev nerveSS : SimplicialObject TopCat.{0} :=
  Functor.pi' (fun _ => 𝟭 _) ⋙ nerveOne ⋙ DeltaGenerated.deltaGeneratedToTop

/-- A `k`-simplex of the nerve as a monotone map `[k] → [1]`. -/
def sval {k : ℕ} (v : nerveSS _⦋k⦌) : Fin (k + 1) →o Fin 2 := v

/-- Every path in a level of the nerve is constant. -/
theorem nerveSS_joined {k : ℕ} (a b : nerveSS _⦋k⦌) (h : Joined a b) : a = b :=
  eq_of_joined_discrete (Y := Fin (k + 1) →o Fin 2) a b h

/-- A map `I → X_k` is constant. -/
theorem nerveSS_const {k : ℕ} (γ : C(I, nerveSS _⦋k⦌)) (t : I) : γ t = γ 0 := by
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  exact nerveSS_joined _ _ ((PathConnectedSpace.joined t 0).map γ.continuous)

/-- The source and target vertices of an edge. -/
theorem sval_δ_one (f : nerveSS _⦋1⦌) : sval (nerveSS.δ 1 f) 0 = sval f 0 := rfl

/-- The target vertex of an edge. -/
theorem sval_δ_zero (f : nerveSS _⦋1⦌) : sval (nerveSS.δ 0 f) 0 = sval f 1 := rfl

/-- Vertices are determined by their value. -/
theorem vertex_ext {x y : nerveSS _⦋0⦌} (h : sval x 0 = sval y 0) : x = y := by
  have h' : ∀ i : Fin 1, sval x i = sval y i := fun i => by rw [Fin.fin_one_eq_zero i]; exact h
  exact (OrderHom.ext _ _ (funext h') : sval x = sval y)

/-- An edge `f` with `f 0 < f 1` (the edge `0 → 1`) is not invertible. -/
theorem not_isInvertible_nerveSS (f : nerveSS _⦋1⦌) (h₀ : sval f 0 = 0) (h₁ : sval f 1 = 1) :
    ¬ nerveSS.IsInvertible f := by
  rintro ⟨x, y, a, b, -, -, ⟨hf, -⟩, -, -, -, -⟩
  obtain ⟨q, -⟩ := Quotient.exists_rep b
  obtain ⟨⟨γ, g, _⟩, hγ₀, hγ₁⟩ := q
  have e₁ : (γ 0).1 = (γ 1).1 := nerveSS_joined _ _
    ⟨⟨⟨fun t => (γ t).1, by fun_prop⟩, rfl, rfl⟩⟩
  have e₂ : (γ 0).2 = (γ 1).2 := nerveSS_joined _ _
    ⟨⟨⟨fun t => (γ t).2, by fun_prop⟩, rfl, rfl⟩⟩
  rw [hγ₀, hγ₁] at e₁ e₂
  have hx := congrArg (fun v => sval v 0) (congrArg Prod.fst hf)
  have hy := congrArg (fun v => sval v 0) (congrArg Prod.snd hf)
  have g₀ := congrArg (fun v => sval v 0) e₁
  have g₁ := congrArg (fun v => sval v 0) e₂
  simp only [sval_δ_one, sval_δ_zero] at hx hy g₀ g₁
  have hg : sval g 0 ≤ sval g 1 := (sval g).monotone (by decide)
  have : sval g 1 = 0 := g₁.trans (hx.symm.trans h₀)
  have : sval g 0 = 1 := g₀.trans (hy.symm.trans h₁)
  simp_all

/-- In the Delta-generated coreflection of a space whose paths are constant, every path
is constant. -/
theorem eq_of_joined_coreflect {T : TopCat.{0}} (hT : ∀ a b : T, Joined a b → a = b)
    (a b : TopCat.toDeltaGenerated.obj T) (h : Joined a b) : a = b :=
  hT a b (h.map (DeltaGenerated.coreflectorAdjunction.counit.app T).hom.continuous)

/-- Two edges with the same vertices are equal. -/
theorem edge_ext {f g : nerveSS _⦋1⦌} (h₀ : sval f 0 = sval g 0) (h₁ : sval f 1 = sval g 1) :
    f = g := by
  have h' : ∀ i : Fin 2, sval f i = sval g i := fun i => by
    fin_cases i
    exacts [h₀, h₁]
  exact (OrderHom.ext _ _ (funext h') : sval f = sval g)

/-- The discrete nerve of `[1]` is a Segal space. -/
theorem isSegalSpace_nerveSS : nerveSS.IsSegalSpace := by
  intro m
  refine weq_of_bijective _ (eq_of_joined_coreflect fun a b ⟨γ⟩ => ?_) ⟨fun s s' h => ?_, ?_⟩
  · refine Subtype.ext (Prod.ext (funext fun i => nerveSS_joined _ _
      (Joined.map ⟨γ⟩ (f := fun e => e.1.1 i) (by fun_prop))) (funext fun i =>
        ContinuousMap.ext fun t => nerveSS_joined _ _
          (Joined.map ⟨γ⟩ (f := fun e => e.1.2 i t) (by fun_prop))))
  · have he : ∀ i : Fin (m + 1), nerveSS.map (mkOfSucc i).op s = nerveSS.map (mkOfSucc i).op s' :=
      fun i => congrFun (congrArg Prod.fst (congrArg Subtype.val h)) i
    have hj : ∀ j, sval s j = sval s' j := fun j => by
      induction j using Fin.cases with
      | zero => exact congrArg (fun v : nerveSS _⦋1⦌ => sval v 0) (he 0)
      | succ i => exact congrArg (fun v : nerveSS _⦋1⦌ => sval v 1) (he i)
    exact (OrderHom.ext _ _ (funext hj) : sval s = sval s')
  · rintro ⟨⟨e, γ⟩, hγ⟩
    have hv : ∀ k : Fin m, sval (e k.castSucc) 1 = sval (e k.succ) 0 := fun k => by
      have h := nerveSS_const (γ k) 1
      rw [(hγ k).1, (hγ k).2] at h
      exact (congrArg (fun v => sval v 0) h).symm
    let F : Fin (m + 2) → Fin 2 := Fin.cases (sval (e 0) 0) (fun i => sval (e i) 1)
    have hF : ∀ i : Fin (m + 1), F i.castSucc = sval (e i) 0 := fun i => by
      induction i using Fin.cases with
      | zero => rfl
      | succ k => exact hv k
    have hmono : Monotone F := Fin.monotone_iff_le_succ.2 fun i => by
      rw [hF]
      exact (sval (e i)).monotone (by decide)
    let s : nerveSS _⦋m + 1⦌ := (⟨F, hmono⟩ : Fin (m + 2) →o Fin 2)
    have hedge : ∀ i : Fin (m + 1), nerveSS.map (mkOfSucc i).op s = e i := fun i =>
      edge_ext (hF i) rfl
    refine ⟨s, Subtype.ext (Prod.ext (funext hedge) (funext fun i =>
      ContinuousMap.ext fun t => ?_))⟩
    change nerveSS.δ 0 (nerveSS.map (mkOfSucc i.castSucc).op s) = γ i t
    rw [hedge, nerveSS_const (γ i) t, (hγ i).1]

/-- The discrete nerve of `[1]` is complete (its invertible edges are the degenerate
ones). -/
theorem isComplete_nerveSS : nerveSS.IsComplete := by
  refine ⟨fun x => isInvertible_σ _ x, weq_of_bijective _
    (eq_of_joined_coreflect fun a b h => Subtype.ext (nerveSS_joined _ _
      (h.map continuous_subtype_val))) ⟨fun x y h => vertex_ext
        (congrArg (fun v : nerveSS.invertibles => sval v.1 0) h), ?_⟩⟩
  rintro ⟨f, hf⟩
  by_cases hab : sval f 0 = sval f 1
  · exact ⟨nerveSS.δ 1 f, Subtype.ext (edge_ext rfl hab)⟩
  · have key : ∀ a b : Fin 2, a ≤ b → a ≠ b → a = 0 ∧ b = 1 := by decide
    obtain ⟨h₀, h₁⟩ := key _ _ ((sval f).monotone (by decide)) hab
    exact absurd hf (not_isInvertible_nerveSS f h₀ h₁)

/-- The discrete nerve of `[1]` as an (∞,1)-category. -/
abbrev nerveCat : InftyNCategory.{0} 1 :=
  ⟨nerveOne, (isCompleteSegalSpace_one_iff nerveOne).2 ⟨isSegalSpace_nerveSS, isComplete_nerveSS⟩⟩

/-- The discrete space `Bool`. -/
abbrev boolSp : DeltaGenerated.{0} := TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Bool)

/-- The point `b` of `Bool`, as a map of 0-fold simplicial spaces. -/
def constMap (b : Bool) : ptN 0 ⟶ (Functor.const _).obj boolSp where
  app _ := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ b))
  naturality _ _ _ := rfl

/-- The levelwise weak homotopy equivalences, whose localisation is `Ho`. -/
abbrev Wn (n : ℕ) := NFoldSimplicialObject.levelwiseWeakEquivalences.{0} n

/-- Every (∞,n)-category is its own completion. -/
theorem nonempty_completion_self {n : ℕ} (C : InftyNCategory.{0} n) :
    Nonempty (NFoldSimplicialObject.Completion C.obj) :=
  ⟨⟨C, 𝟙 _, fun D => ⟨fun g g' h => by simpa using h, fun g => ⟨g, by simp⟩⟩⟩⟩

/-- Two completions of the same n-fold simplicial space are isomorphic in `Ho`. -/
theorem completion_unique {n : ℕ} {X : NFoldSimplicialObject n DeltaGenerated.{0}}
    (c₁ c₂ : NFoldSimplicialObject.Completion X) :
    Nonempty ((Wn n).Q.obj c₁.obj.obj ≅ (Wn n).Q.obj c₂.obj.obj) := by
  obtain ⟨g, hg⟩ := (c₁.bijective c₂.obj).2 ((Wn n).Q.map c₂.map)
  obtain ⟨h, hh⟩ := (c₂.bijective c₁.obj).2 ((Wn n).Q.map c₁.map)
  have hg' : (Wn n).Q.map c₁.map ≫ g = (Wn n).Q.map c₂.map := hg
  have hh' : (Wn n).Q.map c₂.map ≫ h = (Wn n).Q.map c₁.map := hh
  refine ⟨⟨g, h, (c₁.bijective c₁.obj).1 ?_, (c₂.bijective c₂.obj).1 ?_⟩⟩
  · dsimp only
    rw [← Category.assoc, hg', hh', Category.comp_id]
  · dsimp only
    rw [← Category.assoc, hh', hg', Category.comp_id]

/-- Model (Lurie, Remark 2.1.40): the nerve of `[1]`, a complete 1-fold Segal space (`nerveCat`),
is its own completion, with the identity as completion map; precomposition with the identity is
the identity of `Ho(N[1], D)` for every (∞,1)-category `D`. -/
noncomputable def completionNerve : NFoldSimplicialObject.Completion nerveOne where
  obj := nerveCat
  map := 𝟙 _
  bijective _ := ⟨fun g g' h => by simpa using h, fun g => ⟨g, by simp⟩⟩

/-- The completion of `N[1]` recorded by `completionNerve` is `N[1]` itself. -/
theorem completionNerve_obj : completionNerve.obj = nerveCat := rfl

/-- The completion map of `completionNerve` is the identity. -/
theorem completionNerve_map : completionNerve.map = 𝟙 nerveOne := rfl

/-- Unfolding: a map of n-fold simplicial spaces is a levelwise weak homotopy equivalence exactly
when each of its components, one for every multi-index `(k_1, …, k_n)`, is a weak homotopy
equivalence of spaces. -/
theorem levelwiseWeakEquivalences_iff {n : ℕ} {A B : NFoldSimplicialObject n DeltaGenerated.{0}}
    (f : A ⟶ B) : NFoldSimplicialObject.levelwiseWeakEquivalences n f ↔
      ∀ k : Fin n → SimplexCategoryᵒᵖ, DeltaGenerated.weakHomotopyEquivalences (f.app k) :=
  Iff.rfl

/-- The notion given back on spaces: between constant n-fold simplicial spaces, the map induced
by a map of spaces is a levelwise weak homotopy equivalence exactly when the map of spaces is a
weak homotopy equivalence. -/
theorem levelwiseWeakEquivalences_const_map_iff (n : ℕ) {X Y : DeltaGenerated.{0}} (f : X ⟶ Y) :
    NFoldSimplicialObject.levelwiseWeakEquivalences n
        ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).map f) ↔
      DeltaGenerated.weakHomotopyEquivalences f :=
  ⟨fun h => h fun _ => op ⦋0⦌, fun h _ => h⟩

/-- Example (a weak equivalence that is not an isomorphism, first half): the map from the constant
n-fold simplicial space at the line `ℝ¹` to the point is a levelwise weak homotopy equivalence,
the line being contractible. -/
theorem levelwiseWeakEquivalences_toPt_line (n : ℕ) :
    NFoldSimplicialObject.levelwiseWeakEquivalences n
      (toPt ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj (DeltaGenerated.of (D 1)))) := by
  intro k
  have h0 := ZerothHomotopy.subsingleton_of_pathConnectedSpace (D 1)
  have h1 := ZerothHomotopy.subsingleton_of_subsingleton PUnit.{1}
  refine ⟨⟨fun a b _ => h0.elim a b, fun b => ⟨ZerothHomotopy.mk (0 : D 1), h1.elim _ b⟩⟩,
    fun m x => ?_⟩
  have hk0 := HomotopyGroup.subsingleton_of_module (Fin m) (E := D 1) x
  have hkn := HomotopyGroup.subsingleton_of_subsingleton (Fin m) (X := PUnit.{1}) PUnit.unit
  exact ⟨fun a b _ => hk0.elim a b, fun b => ⟨default, hkn.elim _ b⟩⟩

/-- Example (second half): that map is not an isomorphism of n-fold simplicial spaces, the line
having two distinct points; so the levelwise weak homotopy equivalences are more than the
isomorphisms. -/
theorem not_isIso_toPt_line (n : ℕ) :
    ¬ IsIso (toPt ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj (DeltaGenerated.of (D 1)))) := by
  intro h
  have key : ∀ x : D 1, (inv ((toPt ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj
      (DeltaGenerated.of (D 1)))).app fun _ => op ⦋0⦌)).hom.hom PUnit.unit = x := fun x =>
    congrArg (fun g : DeltaGenerated.of (D 1) ⟶ DeltaGenerated.of (D 1) => g.hom.hom x)
      (IsIso.hom_inv_id ((toPt ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj
        (DeltaGenerated.of (D 1)))).app fun _ => op ⦋0⦌))
  exact zero_ne_one (α := ℝ) (congrFun ((key fun _ => 0).symm.trans (key fun _ => 1)) 0)

/-- Non-instance: the map from the constant n-fold simplicial space at the discrete two-point
space to the point is not a levelwise weak homotopy equivalence: it identifies two path
components. So not every map is one. -/
theorem not_levelwiseWeakEquivalences_toPt_bool (n : ℕ) :
    ¬ NFoldSimplicialObject.levelwiseWeakEquivalences n
      (toPt ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj boolSp)) := by
  intro h
  have hw := (h fun _ => op ⦋0⦌).1.1
  have h2 : ZerothHomotopy.mk (X := boolSp) true = ZerothHomotopy.mk (X := boolSp) false :=
    hw rfl
  exact Bool.noConfusion (show true = false from
    eq_of_joined_discrete (Y := Bool) _ _ (Quotient.exact h2))

/-- Non-instance: the inclusion of one of the two points of the discrete two-point space is not
a levelwise weak homotopy equivalence of 0-fold simplicial spaces: it misses a path
component. -/
theorem not_levelwiseWeakEquivalences_constMap (b : Bool) :
    ¬ NFoldSimplicialObject.levelwiseWeakEquivalences 0 (constMap b) := by
  intro h
  obtain ⟨a, ha⟩ := surjective_of_weq _ (eq_of_joined_discrete (Y := Bool))
    (h fun i => i.elim0) (!b)
  cases b <;> exact Bool.noConfusion (show _ = _ from ha)

/-- Isomorphisms of n-fold simplicial spaces are levelwise weak homotopy equivalences. -/
theorem isomorphisms_le_levelwiseWeakEquivalences (n : ℕ) :
    MorphismProperty.isomorphisms (NFoldSimplicialObject n DeltaGenerated.{0}) ≤
      NFoldSimplicialObject.levelwiseWeakEquivalences n := by
  intro A B f hf k
  have : IsIso f := hf
  exact DeltaGeneratedQuillen.p1_weq_iso _ (MorphismProperty.isomorphisms.infer_property (f.app k))

/-- The levelwise weak homotopy equivalences have the two-out-of-three property: of `f`, `g` and
`f ≫ g`, if two are levelwise weak homotopy equivalences then so is the third. -/
theorem levelwiseWeakEquivalences_hasTwoOutOfThreeProperty (n : ℕ) :
    (NFoldSimplicialObject.levelwiseWeakEquivalences.{0} n).HasTwoOutOfThreeProperty := by
  have h5 : DeltaGenerated.weakHomotopyEquivalences.{0}.HasTwoOutOfThreeProperty :=
    DeltaGeneratedQuillen.h5
  exact
    { comp_mem := fun f g hf hg k =>
        DeltaGenerated.weakHomotopyEquivalences.comp_mem _ _ (hf k) (hg k)
      of_postcomp := fun f g hg hfg k =>
        DeltaGenerated.weakHomotopyEquivalences.of_postcomp _ _ (hg k) (hfg k)
      of_precomp := fun f g hf hfg k =>
        DeltaGenerated.weakHomotopyEquivalences.of_precomp _ _ (hf k) (hfg k) }

/-- Example (not constant): the product of the map from the line to the point with the identity
of the discrete nerve of `[1]`, a map `ℝ¹ × N[1] → ∗ × N[1]`, is a levelwise weak homotopy
equivalence. -/
theorem levelwiseWeakEquivalences_prod_map_toPt_line :
    NFoldSimplicialObject.levelwiseWeakEquivalences 1 (Limits.prod.map
      (toPt ((Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj (DeltaGenerated.of (D 1))))
      (𝟙 nerveOne)) :=
  NFoldSimplicialObject.levelwiseWeakEquivalences_prod_map_id nerveOne _
    (levelwiseWeakEquivalences_toPt_line 1)

/-- A completion which is not the identity: the point is a completion of the constant n-fold
simplicial space at the line, by the map to the point, which is no isomorphism
(`not_isIso_toPt_line`) but is one in `Ho`. -/
noncomputable def completionLine (n : ℕ) : NFoldSimplicialObject.Completion
    ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj (DeltaGenerated.of (D 1))) where
  obj := ptCat n
  map := toPt _
  bijective D := by
    have h : IsIso ((Wn n).Q.map (toPt ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj
        (DeltaGenerated.of (_root_.Fin 1 → ℝ))))) :=
      Localization.inverts (Wn n).Q (Wn n) _ (levelwiseWeakEquivalences_toPt_line n)
    exact ⟨fun g g' e => (cancel_epi _).1 e, fun g => ⟨inv _ ≫ g, IsIso.hom_inv_id_assoc _ g⟩⟩

/-- A completion of the discrete two-point space still has two components, so the map to the point
is none. -/
theorem components_completion_bool
    (c : NFoldSimplicialObject.Completion (InftyNCategory.ofSpace boolSp).obj) :
    Nonempty (ZerothHomotopy boolSp ≃ ZerothHomotopy (c.obj.obj.obj fun i => i.elim0)) := by
  obtain ⟨g, hg⟩ := (c.bijective (InftyNCategory.ofSpace boolSp)).2 (𝟙 _)
  have hg' : (Wn 0).Q.map c.map ≫ g = 𝟙 _ := hg
  exact DeltaGenerated.nonempty_zerothHomotopy_equiv_of_iso_Q (fun i : Fin 0 => i.elim0)
    ⟨(Wn 0).Q.map c.map, g, hg', (c.bijective c.obj).1 (by
      show _ ≫ g ≫ _ = _ ≫ 𝟙 _
      rw [← Category.assoc, hg', Category.id_comp, Category.comp_id])⟩

/-- In the homotopy category `Ho`, the localisation at the levelwise weak homotopy equivalences,
the constant n-fold simplicial space at the line becomes isomorphic to the point. -/
theorem nonempty_iso_Q_line_pt (n : ℕ) :
    Nonempty ((NFoldSimplicialObject.levelwiseWeakEquivalences n).Q.obj
        ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj (DeltaGenerated.of (D 1))) ≅
      (NFoldSimplicialObject.levelwiseWeakEquivalences n).Q.obj (ptN n)) :=
  ⟨Localization.isoOfHom _ _ _ (levelwiseWeakEquivalences_toPt_line n)⟩

/-- Non-instance (levelwise, not after realisation): the map from the discrete nerve of `[1]` to
the point is not a levelwise weak homotopy equivalence, its space of objects having two points;
yet the realisation of the nerve is an interval, which is contractible. -/
theorem not_levelwiseWeakEquivalences_toPt_nerveOne :
    ¬ NFoldSimplicialObject.levelwiseWeakEquivalences 1 (toPt nerveOne) := by
  intro h
  have hw := (h fun _ => op ⦋0⦌).1.1
  have h2 : ZerothHomotopy.mk (X := nerveOne.obj fun _ => op ⦋0⦌)
        (OrderHom.const (Fin 1) (0 : Fin 2)) =
      ZerothHomotopy.mk (X := nerveOne.obj fun _ => op ⦋0⦌)
        (OrderHom.const (Fin 1) (1 : Fin 2)) := hw rfl
  have h3 := eq_of_joined_discrete (Y := Fin 1 →o Fin 2) _ _ (Quotient.exact h2)
  exact absurd (congrArg (fun z : Fin 1 →o Fin 2 => z 0) h3) (by decide)

/-- The two vertices of the nerve of `[1]`, as a map from the constant simplicial set at
the two-point set: in every degree the vertex `i` goes to the constant simplex at `i`. -/
def vertexIncl : (Functor.const SimplexCategoryᵒᵖ).obj (Fin 2) ⟶ intervalSS where
  app k := TypeCat.ofHom fun i => OrderHom.const (Fin (k.unop.len + 1)) i
  naturality _ _ _ := rfl

/-- The inclusion of the two vertices into the discrete nerve of `[1]`, as a map of
1-fold simplicial spaces. -/
abbrev vertexInclOne :
    (Pi.eval (fun _ : Fin 1 => SimplexCategoryᵒᵖ) 0 ⋙
      (Functor.const SimplexCategoryᵒᵖ).obj (Fin 2) ⋙ TopCat.discrete ⋙
        TopCat.toDeltaGenerated) ⟶ nerveOne :=
  Functor.whiskerLeft _ (Functor.whiskerRight vertexIncl
    (TopCat.discrete ⋙ TopCat.toDeltaGenerated))

/-- Non-instance (every level counts, not only the space of objects): the inclusion of the two
vertices into the discrete nerve of `[1]` is a weak homotopy equivalence on the spaces of
objects, where it is a bijection of discrete spaces, but it is not a levelwise weak homotopy
equivalence: on the spaces of edges it misses the edge `0 → 1`. -/
theorem not_levelwiseWeakEquivalences_vertexInclOne :
    DeltaGenerated.weakHomotopyEquivalences (vertexInclOne.app fun _ => op ⦋0⦌) ∧
      ¬ NFoldSimplicialObject.levelwiseWeakEquivalences 1 vertexInclOne := by
  refine ⟨weq_of_bijective _ (eq_of_joined_discrete (Y := Fin 1 →o Fin 2))
    ⟨fun i j hij => congrArg (fun z : Fin 1 →o Fin 2 => z 0) hij, fun v =>
      ⟨(show Fin 1 →o Fin 2 from v) 0, OrderHom.ext _ _ (funext fun i => by
        rw [Fin.fin_one_eq_zero i]; rfl)⟩⟩, fun h => ?_⟩
  obtain ⟨a, ha⟩ := surjective_of_weq _ (eq_of_joined_discrete (Y := Fin 2 →o Fin 2))
    (h fun _ => op ⦋1⦌) (OrderHom.id : Fin 2 →o Fin 2)
  have h₀ : (show Fin 2 from a) = 0 := congrArg (fun z : Fin 2 →o Fin 2 => z 0) ha
  have h₁ : (show Fin 2 from a) = 1 := congrArg (fun z : Fin 2 →o Fin 2 => z 1) ha
  exact absurd (h₀.symm.trans h₁) (by decide)

/-- Instance (a strict 2-category): the 2-fold nerve, with discrete levels, of the 2-category
with two objects, two parallel 1-morphisms `f`, `g` between them and one invertible 2-cell
`f ⟹ g` is a 2-fold Segal space: its slices in both directions are Segal spaces, and the
spaces `X_{0,•}` and `X_{c,0}` are essentially constant. -/
theorem isSegalSpace_twoCell :
    NFoldSimplicialObject.IsSegalSpace NFoldSimplicialObject.twoCell :=
  ⟨NFoldSimplicialObject.isSegalSpace_slice_twoCell,
    NFoldSimplicialObject.weq_degeneracy_twoCell⟩

/-- Non-instance (completeness in the last direction is asked over every value of the earlier
coordinates, not only over `0`): the 2-fold Segal space of the 2-category with one invertible
2-cell `f ⟹ g` is not complete. In the Segal space `X_{1,•}` of 1-morphisms and 2-cells the
2-cell is an invertible edge that is not degenerate; the Segal spaces `X_{•,c}` and `X_{0,•}`
are complete. -/
theorem not_isCompleteSegalSpace_twoCell :
    ¬ NFoldSimplicialObject.IsCompleteSegalSpace NFoldSimplicialObject.twoCell := fun h => by
  have h1 := h.2 1 fun _ => op ⦋1⦌
  rw [NFoldSimplicialObject.pi'_comp_twoCell_eq_column (c := op ⦋1⦌) (by rfl) (by rfl)] at h1
  exact NFoldSimplicialObject.not_isComplete_twoCellColumn_one h1

/-- Characterisation (a family on which the condition holds for some members and fails for
others): a simplicial set `Y` with discrete levels, a 1-fold simplicial space, is a 1-fold Segal
space exactly when `Y` is strict Segal, every path of edges being the spine of exactly one
simplex. Nerves of categories are of this kind. -/
theorem isSegalSpace_discrete_iff_isStrictSegal (Y : SSet.{0}) :
    NFoldSimplicialObject.IsSegalSpace
        (Pi.eval (fun _ : Fin 1 => SimplexCategoryᵒᵖ) 0 ⋙ Y ⋙ TopCat.discrete ⋙
          TopCat.toDeltaGenerated) ↔
      Y.IsStrictSegal :=
  (isSegalSpace_one_iff _).trans (SimplicialObject.isSegalSpace_discreteSpace_iff Y)

/-- Non-instance (the Segal condition itself, not globularity): the horn `Λ[2, 1]` with discrete
levels is not a 1-fold Segal space. Its two edges `0 → 1` and `1 → 2` have no composite. -/
theorem not_isSegalSpace_discrete_horn :
    ¬ NFoldSimplicialObject.IsSegalSpace
      (Pi.eval (fun _ : Fin 1 => SimplexCategoryᵒᵖ) 0 ⋙ (Λ[2, 1] : SSet.{0}) ⋙ TopCat.discrete ⋙
        TopCat.toDeltaGenerated) := fun h =>
  HigherCat.not_isStrictSegal_horn_two_one ((isSegalSpace_discrete_iff_isStrictSegal _).1 h)

/-- Non-instance with levels that are not discrete (the Segal condition asks for homotopy fibre
products, not strict ones): the nerve of the topological category with the interval `[0, 1]` as
space of objects and one arrow `e : 0 → 1` beside the identities is Segal in the strict sense, the
maps `X_{n+1} → X_1 ×_{X_0} ⋯ ×_{X_0} X_1` being homeomorphisms, and it is not a 1-fold Segal
space: `(e, e, γ)`, with `γ` a path from `1` to `0`, is not reached on path components. -/
theorem not_isSegalSpace_arrowOverInterval :
    (∀ n, IsHomeomorph (SimplicialObject.ArrowChain.spine n)) ∧
      ¬ NFoldSimplicialObject.IsSegalSpace
        (Pi.eval (fun _ : Fin 1 => SimplexCategoryᵒᵖ) 0 ⋙ SimplicialObject.arrowChains ⋙
          TopCat.toDeltaGenerated) :=
  ⟨SimplicialObject.ArrowChain.isHomeomorph_spine, fun h =>
    SimplicialObject.not_isSegalSpace_arrowOverInterval ((isSegalSpace_one_iff _).1 h)⟩

/-- Agreement with the n-fold Segal spaces whose levels are simplicial sets,
`HigherCat.IsNFoldSegal`: for a simplicial set `Y` with discrete levels, read as a 1-fold
simplicial space with topological spaces and with simplicial sets as levels, the two conditions
hold together. Both say that `Y` is strict Segal. -/
theorem isSegalSpace_discrete_iff_isNFoldSegal (Y : SSet.{0}) :
    NFoldSimplicialObject.IsSegalSpace
        (Pi.eval (fun _ : Fin 1 => SimplexCategoryᵒᵖ) 0 ⋙ Y ⋙ TopCat.discrete ⋙
          TopCat.toDeltaGenerated) ↔
      HigherCat.IsNFoldSegal
        (HigherCat.NUpleSimplicialSpace.ofSimplicial.obj (Y ⋙ HigherCat.discrete)) := by
  rw [isSegalSpace_discrete_iff_isStrictSegal,
    HigherCat.NUpleSimplicialSpace.isNFoldSegal_ofSimplicial_iff,
    HigherCat.isSegalSpace_comp_discrete_iff_isStrictSegal]

/-- Characterisation (a family on which the condition holds for some members and fails for
others): the nerve of a preorder `P` with discrete levels, a 1-fold simplicial space, is a
complete 1-fold Segal space exactly when `P` is a partial order. It is always a Segal space,
and its invertible 1-morphisms are the pairs `a ≤ b` with `b ≤ a`. -/
theorem isCompleteSegalSpace_nerve_iff_antisymm (P : Type) [Preorder P] :
    NFoldSimplicialObject.IsCompleteSegalSpace
        (Pi.eval (fun _ : Fin 1 => SimplexCategoryᵒᵖ) 0 ⋙ nerve P ⋙ TopCat.discrete ⋙
          TopCat.toDeltaGenerated) ↔
      ∀ a b : P, a ≤ b → b ≤ a → a = b :=
  (isCompleteSegalSpace_one_iff _).trans
    ⟨fun h => SimplicialObject.isComplete_preorderNerveSpace_iff.1 h.2,
      fun h => ⟨SimplicialObject.isSegalSpace_preorderNerveSpace,
        SimplicialObject.isComplete_preorderNerveSpace_iff.2 h⟩⟩

/-- Agreement with the complete n-fold Segal spaces whose levels are simplicial sets,
`HigherCat.IsCompleteNFoldSegal`: for the nerve of a preorder `P` with discrete levels, read as
a 1-fold simplicial space with topological spaces and with simplicial sets as levels, the two
conditions hold together. Both say that `P` is a partial order. -/
theorem isCompleteSegalSpace_nerve_iff_isCompleteNFoldSegal (P : Type) [Preorder P] :
    NFoldSimplicialObject.IsCompleteSegalSpace
        (Pi.eval (fun _ : Fin 1 => SimplexCategoryᵒᵖ) 0 ⋙ nerve P ⋙ TopCat.discrete ⋙
          TopCat.toDeltaGenerated) ↔
      HigherCat.IsCompleteNFoldSegal
        (HigherCat.NUpleSimplicialSpace.ofSimplicial.obj (nerve P ⋙ HigherCat.discrete)) := by
  rw [isCompleteSegalSpace_nerve_iff_antisymm,
    HigherCat.NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff,
    HigherCat.isCompleteSegalSpace_nerve_comp_discrete_iff]
  constructor
  · intro h a b f hf
    exact ⟨h a b (leOfHom f) (leOfHom (inv f)), Subsingleton.elim _ _⟩
  · intro h a b hab hba
    obtain ⟨e, -⟩ := h a b (homOfLE hab)
      ⟨⟨homOfLE hba, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    exact e

/-- Non-instance (the Segal condition in one direction is asked over every value of the other
coordinates, not only over `0` in the later ones): the nerve `X` of the simplicial group of
integral 2-cochains of the simplices, with discrete levels, is not a 2-fold Segal space. Its row
`X_{•,0}` is a point and its columns `X_{a,•}` are nerves of groups, so they are Segal spaces;
but the row `X_{•,1}`, the 2-cochains themselves, is not one: the 2-simplex has two cochains
`0` and `1` with the same restrictions to its edges. -/
theorem not_isSegalSpace_cochainNerve :
    (NFoldSimplicialObject.cochainRow (op ⦋0⦌)).IsSegalSpace ∧
      (∀ c, (NFoldSimplicialObject.cochainColumn c).IsSegalSpace) ∧
      ¬ NFoldSimplicialObject.IsSegalSpace NFoldSimplicialObject.cochainNerve :=
  ⟨NFoldSimplicialObject.isSegalSpace_cochainRow_zero,
    NFoldSimplicialObject.isSegalSpace_cochainColumn, fun h => by
      have h1 := h.1 0 fun _ => op ⦋1⦌
      rw [NFoldSimplicialObject.pi'_comp_cochainNerve_eq_row (c := op ⦋1⦌) (by rfl) (by rfl)] at h1
      exact NFoldSimplicialObject.not_isSegalSpace_cochainRow_one h1⟩

/-- Agreement with `HigherCat.IsNFoldSegal` in two directions, on a diagram where globularity
fails: the diagram `(k, l) ↦ N([1])_l` with discrete levels, which is `vertical` with topological
spaces as levels and the same diagram on Mathlib's nerve of `Fin 2` with simplicial sets as
levels, is a 2-fold Segal space in neither reading: where the first index is `0` it still
depends on the second. -/
theorem isSegalSpace_vertical_iff_isNFoldSegal :
    NFoldSimplicialObject.IsSegalSpace vertical ↔
      HigherCat.IsNFoldSegal
        (HigherCat.secondDirection (HigherCat.discreteLevels (nerve (Fin 2)))) :=
  iff_of_false not_isSegalSpace_vertical HigherCat.not_isNFoldSegal_secondDirection_nerve_fin_two

/-- Example (Lurie, Remark 2.1.40, for a Segal space that is not complete): if any two elements of a
preorder `P` are related, the point is a completion of the nerve of `P` with discrete levels. Such a
`P` is a groupoid in which every object has exactly one morphism to every other. -/
noncomputable def completionIndiscrete (P : Type) [Preorder P] [Nonempty P]
    (hP : ∀ a b : P, a ≤ b) : NFoldSimplicialObject.Completion
      (Pi.eval (fun _ : Fin 1 => SimplexCategoryᵒᵖ) 0 ⋙ nerve P ⋙ TopCat.discrete ⋙
        TopCat.toDeltaGenerated) where
  obj := ptCat 1
  map := toPt _
  bijective D := NFoldSimplicialObject.bijective_comp_of_forall_le hP
    (Classical.arbitrary P) _ D.property

/-- An element of a preorder as an object of its nerve. -/
def nerveObject {P : Type} [Preorder P] (a : P) : (SimplicialObject.preorderNerveSpace P) _⦋0⦌ :=
  SimplicialObject.preorderNerveSpace.ofMonotone (F := fun _ : Fin 1 => a) fun _ _ _ => le_rfl

/-- Two elements of a preorder that are joined by a path in the nerve are equal. -/
theorem eq_of_joined_nerveObject {P : Type} [Preorder P] {a b : P}
    (h : Joined (nerveObject a) (nerveObject b)) : a = b :=
  congrArg (fun v => (SimplicialObject.preorderNerveSpace.chain v).obj 0)
    (SimplicialObject.discreteSpace.eq_of_joined (Y := nerve P) _ _ h)

/-- A completion need not be a weak equivalence: the completion map of `completionIndiscrete` is one
only if `P` has a single element. It identifies the isomorphic objects of the Segal space. -/
theorem levelwiseWeakEquivalences_completionIndiscrete_map_iff (P : Type) [Preorder P] [Nonempty P]
    (hP : ∀ a b : P, a ≤ b) :
    NFoldSimplicialObject.levelwiseWeakEquivalences 1 (completionIndiscrete P hP).map ↔
      Subsingleton P := by
  refine ⟨fun h => ⟨fun a b => eq_of_joined_nerveObject (Quotient.exact
    ((h fun _ => op ⦋0⦌).1.1 (a₁ := .mk (nerveObject a)) (a₂ := .mk (nerveObject b)) rfl))⟩,
    fun h k => weq_of_bijective _ (fun _ _ _ => rfl) ⟨fun a b _ => ?_, fun _ => ⟨?_, rfl⟩⟩⟩
  · exact SimplicialObject.preorderNerveSpace.ext (k := (k 0).unop.len) fun _ =>
      Subsingleton.elim _ _
  · exact SimplicialObject.preorderNerveSpace.ofMonotone (k := (k 0).unop.len)
      (F := fun _ => Classical.arbitrary P) fun _ _ _ => le_rfl

/-- The universal property is asked for complete Segal spaces only: for the Segal space that
`completionIndiscrete` completes, itself not complete, it holds only if `P` has a single element.
The identity of the nerve does not factor through a point, as it distinguishes the objects. -/
theorem bijective_comp_completionIndiscrete_iff (P : Type) [Preorder P] [Nonempty P]
    (hP : ∀ a b : P, a ≤ b) :
    (Function.Bijective fun g : (Wn 1).Q.obj (completionIndiscrete P hP).obj.obj ⟶
        (Wn 1).Q.obj (Pi.eval (fun _ : Fin 1 => SimplexCategoryᵒᵖ) 0 ⋙ nerve P ⋙ TopCat.discrete ⋙
          TopCat.toDeltaGenerated) =>
      (Wn 1).Q.map (completionIndiscrete P hP).map ≫ g) ↔ Subsingleton P := by
  refine ⟨fun h => ⟨fun a b => ?_⟩, fun h => ?_⟩
  · obtain ⟨g, hg⟩ := h.2 ((Wn 1).Q.map (𝟙 _))
    exact eq_of_joined_nerveObject (DeltaGenerated.joined_of_map_comp_eq (fun _ => op ⦋0⦌)
      (ZerothHomotopy.subsingleton_of_subsingleton PUnit.{1}) _ _ g hg (nerveObject a)
        (nerveObject b))
  · have h' : IsIso ((Wn 1).Q.map (completionIndiscrete P hP).map) := Localization.inverts
      (Wn 1).Q (Wn 1) _ ((levelwiseWeakEquivalences_completionIndiscrete_map_iff P hP).2 h)
    exact ⟨fun g g' e => (cancel_epi _).1 e, fun g => ⟨inv _ ≫ g, IsIso.hom_inv_id_assoc _ g⟩⟩

/-- Example (in two directions): the completion of the 2-fold Segal space of the 2-category with two
parallel 1-morphisms `f`, `g` and an invertible 2-cell `f ⟹ g` is the category `[1]`, as an
(∞,2)-category without 2-morphisms but the identities. -/
noncomputable def completionTwoCell :
    NFoldSimplicialObject.Completion NFoldSimplicialObject.twoCell where
  obj := ⟨_, NFoldSimplicialObject.isCompleteSegalSpace_nerveFirst (Fin 2)⟩
  map := NFoldSimplicialObject.twoCellMap
  bijective D := NFoldSimplicialObject.bijective_twoCellMap_comp D.property

/-- The completion map of `completionTwoCell` is a weak equivalence on the spaces of objects, where
it is a bijection of discrete spaces, but not on those of 1-morphisms: it identifies `f` and `g`. -/
theorem not_levelwiseWeakEquivalences_completionTwoCell_map :
    DeltaGenerated.weakHomotopyEquivalences (completionTwoCell.map.app fun _ => op ⦋0⦌) ∧
      ¬ NFoldSimplicialObject.levelwiseWeakEquivalences 2 completionTwoCell.map := by
  refine ⟨DeltaGenerated.weakHomotopyEquivalences_of_bijective _
    (TopCat.eq_of_joined_toDeltaGenerated TopCat.eq_of_joined_discrete)
    ⟨fun z z' h => ?_, fun ρ => ?_⟩, fun h => ?_⟩
  · exact NFoldSimplicialObject.TwoCellSimplex.ext (a := 0) (b := 0)
      (OrderHom.ext _ _ (congrArg (fun ρ : Fin 1 ⥤ Fin 2 => ρ.obj) h))
      ((z.2 rfl).trans (z'.2 rfl).symm)
  · exact ⟨(⟨(⟨(ρ : Fin 1 ⥤ Fin 2).obj, (ρ : Fin 1 ⥤ Fin 2).monotone⟩, fun _ => false),
      fun _ => rfl⟩ : NFoldSimplicialObject.TwoCellSimplex 0 0), rfl⟩
  · let z : Bool → NFoldSimplicialObject.TwoCellSimplex 1 0 := fun b =>
      ⟨(OrderHom.id, fun _ => b), fun h => absurd h (show (0 : Fin 2) ≠ 1 by decide)⟩
    have hz := NFoldSimplicialObject.eq_of_joined_twoCell (z false) (z true)
      (Quotient.exact ((h ![op ⦋1⦌, op ⦋0⦌]).1.1 (a₁ := .mk (z false)) (a₂ := .mk (z true)) rfl))
    exact Bool.noConfusion
      (congrArg (fun z : NFoldSimplicialObject.TwoCellSimplex 1 0 => z.1.2 0) hz)

/-- Characterisation (a family on which the condition holds for some members and fails for
others): the point is a completion of the nerve of a nonempty preorder `P` with discrete levels
exactly when any two elements of `P` are related. -/
theorem exists_completion_nerve_eq_pt_iff (P : Type) [Preorder P] [Nonempty P] :
    (∃ c : NFoldSimplicialObject.Completion
        (Pi.eval (fun _ : Fin 1 => SimplexCategoryᵒᵖ) 0 ⋙ nerve P ⋙ TopCat.discrete ⋙
          TopCat.toDeltaGenerated), c.obj.obj = ptN 1) ↔ ∀ a b : P, a ≤ b := by
  refine ⟨fun ⟨c, hc⟩ a b => ?_, fun h => ⟨completionIndiscrete P h, rfl⟩⟩
  obtain ⟨g, hg⟩ := (c.bijective ⟨_, (isCompleteSegalSpace_nerve_iff_antisymm
    (Antisymmetrization P (· ≤ ·))).2 fun _ _ => le_antisymm⟩).2 ((Wn 1).Q.map
      (Functor.whiskerLeft _ (Functor.whiskerRight (nerveMap (toAntisymmetrization_mono
        (α := P)).functor) (TopCat.discrete ⋙ TopCat.toDeltaGenerated))))
  have hpt : Subsingleton (ZerothHomotopy (c.obj.obj.obj fun _ => op ⦋0⦌)) := by
    rw [hc]
    exact ZerothHomotopy.subsingleton_of_subsingleton PUnit.{1}
  exact (Quotient.exact (eq_of_joined_nerveObject (P := Antisymmetrization P (· ≤ ·))
    (DeltaGenerated.joined_of_map_comp_eq _ hpt _ _ g hg (nerveObject a) (nerveObject b)))).1

end NFoldSegalSanity
