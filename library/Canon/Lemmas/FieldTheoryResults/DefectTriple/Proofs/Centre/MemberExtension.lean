/-
Pointed actions on the fine arrows extend from two parts of the members.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ArrowActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LegDetection
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.MemberDeformation
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RestrictionExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SectionExtension
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory

/-!
# Pointed actions extend from two parts of the members

On fine arrows that use only `A ∪ B` a pointed action is determined by its restrictions to those
that use only `A` and to those that use only `B`: it is read along the square of forgettings on
the cospan of its last sides, and extends from there since the square is inert and covers
(compare Lurie, *Higher algebra*, Lemma 3.1.3.4).

## Main results

* `FieldTheoryResults.DefectTriple.MemberExtension.hasExtensions_memberUnion`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple.MemberExtension

attribute [local instance 2000] Preorder.smallCategory

open ArrowLabels MemberSquare MemberDeformation

/-! ### Smashing with one pointed set -/

/-- Smashing with one pointed set on the left. -/
abbrev smashWith (a : FinPtd.{u}) : FinPtd.{u} ⥤ FinPtd.{u} :=
  Functor.prod' ((Functor.const FinPtd.{u}).obj a) (𝟭 FinPtd.{u}) ⋙ FinPtd.smash

theorem smashWith_ne_none_iff (a : FinPtd.{u}) {b b' : FinPtd.{u}} (f : b ⟶ b')
    (z : Fin ((smashWith a).obj b).card) :
    (smashWith a).map f z ≠ none ↔ f (finProdFinEquiv.symm z).2 ≠ none := by
  change ((some (finProdFinEquiv.symm z).1).bind fun x =>
    (f (finProdFinEquiv.symm z).2).map fun y => finProdFinEquiv (x, y)) ≠ none ↔ _
  rw [Option.bind_some, ne_eq, Option.map_eq_none_iff]

theorem isInert_smashWith (a : FinPtd.{u}) {b b' : FinPtd.{u}} {f : b ⟶ b'}
    (hf : FinPtd.IsInert f) : FinPtd.IsInert ((smashWith a).map f) := by
  intro w
  change ∃! z : Fin (a.card * b.card), ((some (finProdFinEquiv.symm z).1).bind fun x =>
    (f (finProdFinEquiv.symm z).2).map fun y => finProdFinEquiv (x, y)) = some w
  obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective w
  obtain ⟨c, hc, hcu⟩ := hf y
  refine ⟨finProdFinEquiv (x, c), ?_, fun z hz => ?_⟩
  · simp only [Equiv.symm_apply_apply, hc]
    rfl
  · obtain ⟨⟨x', c'⟩, rfl⟩ := finProdFinEquiv.surjective z
    simp only [Equiv.symm_apply_apply, Option.bind_some] at hz
    obtain ⟨y', hy', h⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
    rw [hcu c' hy']

/-- Covering squares stay covering under smashing with one pointed set. -/
theorem isCovering_smashWith (a : FinPtd.{u}) {x y z w : FinPtd.{u}} {f : x ⟶ y} {g : x ⟶ z}
    {h : y ⟶ w} (hc : IsCovering f g h) :
    IsCovering ((smashWith a).map f) ((smashWith a).map g) ((smashWith a).map h) := by
  refine ⟨⟨isInert_smashWith a hc.1.1, isInert_smashWith a hc.1.2.1,
    isInert_smashWith a hc.1.2.2⟩, fun i => ?_, fun i => ?_⟩
  · rw [smashWith_ne_none_iff, smashWith_ne_none_iff]
    exact hc.2.1 _
  · rw [← Functor.map_comp, smashWith_ne_none_iff, smashWith_ne_none_iff, smashWith_ne_none_iff]
    exact hc.2.2 _

/-- A vertex against a square of indices. -/
theorem squareNerveMap_smashWith {W Z : SSet.{u}} (r : W ⟶ NFin.{u}) (x : W _⦋0⦌)
    (s : Sq.{u} ⟶ Z) (p : Z ⟶ NFin.{u}) (Ψ : Fin 2 × Fin 2 ⥤ FinPtd.{u})
    (hΨ : CoherentNerve.squareNerveMap Ψ = s ≫ p) :
    CoherentNerve.squareNerveMap (Ψ ⋙ smashWith (nerveEquiv (r.app _ x))) =
      lift (SSet.const x) s ≫ smashProj r p := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun c => ?_
  have hx : r.app d ((SSet.const x : Sq.{u} ⟶ W).app d c) =
      (Functor.const _).obj (nerveEquiv (r.app _ x)) := by
    refine (NatTrans.naturality_apply r (SimplexCategory.const d.unop ⦋0⦌ 0).op x).trans ?_
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j φ => ?_
    simp
    exact (r.app (op ⦋0⦌) x : ComposableArrows FinPtd.{u} 0).map_id _
  have hs := ConcreteCategory.congr_hom (NatTrans.congr_app hΨ d) c
  change _ = Functor.prod' (r.app d ((SSet.const x : Sq.{u} ⟶ W).app d c))
    (p.app d (s.app d c)) ⋙ FinPtd.smash
  rw [hx]
  exact congrArg (fun F => Functor.prod' ((Functor.const _).obj _) F ⋙ FinPtd.smash) hs

/-! ### Gluing the given values -/

/-- Values on two parts and prescribed ones at the marked point glue. -/
theorem exists_glued_values {P L T₀ T V : SSet.{u}} (m : P _⦋0⦌) (U : L.Subcomplex) (i : T₀ ⟶ T)
    [Mono i] (B : L ⟶ V) (f₁ : (P ⊗ (U : SSet.{u})) ⊗ T ⟶ V) (f₀ : (P ⊗ L) ⊗ T₀ ⟶ V)
    (h : (P ◁ U.ι) ▷ T₀ ≫ f₀ = (P ⊗ (U : SSet.{u})) ◁ i ≫ f₁)
    (h₀ : lift (SSet.const m) (𝟙 L) ▷ T₀ ≫ f₀ = fst L T₀ ≫ B)
    (h₁ : lift (SSet.const m) (𝟙 (U : SSet.{u})) ▷ T ≫ f₁ = fst _ T ≫ U.ι ≫ B) {S : SSet.{u}}
    (q : V ⟶ S) (v : P ⊗ L ⟶ S) (hq₀ : f₀ ≫ q = fst _ _ ≫ v)
    (hq₁ : f₁ ≫ q = fst _ _ ≫ P ◁ U.ι ≫ v) (hqB : B ≫ q = lift (SSet.const m) (𝟙 L) ≫ v) :
    ∃ φ : ((Squares.pointedParams m U).unionProd (Subcomplex.range i) : SSet.{u}) ⟶ V,
      φ ≫ q = Subcomplex.ι _ ≫ fst _ _ ≫ v ∧
      (∀ d (x : P.obj d) (l : (U : SSet.{u}).obj d) (t : T.obj d) hx,
        φ.app d ⟨((x, l.1), t), hx⟩ = f₁.app d ((x, l), t)) ∧
      (∀ d (w : (P ⊗ L).obj d) (t : T₀.obj d) hx,
        φ.app d ⟨(w, i.app d t), hx⟩ = f₀.app d (w, t)) ∧
      ∀ d (x : P.obj d) (l : L.obj d) (t : T.obj d) hx,
        x = (SSet.const m : L ⟶ P).app d l → φ.app d ⟨((x, l), t), hx⟩ = B.app d l := by
  classical
  have hinj : ∀ d, Function.Injective (i.app d) := fun d =>
    (mono_iff_injective _).1 inferInstance
  let R := (Squares.pointedParams m U).unionProd (Subcomplex.range i)
  have hR : ∀ d (z : (R : SSet.{u}).obj d), z.1.1.2 ∉ U.obj d →
      z.1.1.1 ≠ (SSet.const m : L ⟶ P).app d z.1.1.2 → ∃ t₀, i.app d t₀ = z.1.2 := by
    intro d z hU hm
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 z.2 with ht | hx
    · exact ht
    · rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h' | h'
      · exact absurd h' hU
      · exact absurd (Squares.const_app_eq h' z.1.1.2) hm
  let val : ∀ d, (R : SSet.{u}).obj d → V.obj d := fun d z =>
    if hU : z.1.1.2 ∈ U.obj d then f₁.app d ((z.1.1.1, ⟨_, hU⟩), z.1.2)
    else if hm : z.1.1.1 = (SSet.const m : L ⟶ P).app d z.1.1.2 then B.app d z.1.1.2
    else f₀.app d (z.1.1, (hR d z hU hm).choose)
  have hv₁ : ∀ d z (hU : z.1.1.2 ∈ U.obj d),
      val d z = f₁.app d ((z.1.1.1, ⟨_, hU⟩), z.1.2) := fun d z hU => dif_pos hU
  have hvm : ∀ d z, z.1.1.1 = (SSet.const m : L ⟶ P).app d z.1.1.2 →
      val d z = B.app d z.1.1.2 := fun d z hm => by
    by_cases hU : z.1.1.2 ∈ U.obj d
    · rw [hv₁ d z hU]
      refine (congrArg (fun a => f₁.app d ((a, ⟨z.1.1.2, hU⟩), z.1.2)) hm).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d)
        ((⟨z.1.1.2, hU⟩, z.1.2) : ((U : SSet.{u}) ⊗ T).obj d)
    · exact (dif_neg hU).trans (dif_pos hm)
  have hv₀ : ∀ d z t₀, i.app d t₀ = z.1.2 → val d z = f₀.app d (z.1.1, t₀) := by
    intro d z t₀ ht
    by_cases hU : z.1.1.2 ∈ U.obj d
    · rw [hv₁ d z hU, ← ht]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h d)
        (((z.1.1.1, ⟨z.1.1.2, hU⟩), t₀) : ((P ⊗ (U : SSet.{u})) ⊗ T₀).obj d)).symm
    by_cases hm : z.1.1.1 = (SSet.const m : L ⟶ P).app d z.1.1.2
    · rw [hvm d z hm]
      refine Eq.trans ?_ (congrArg (fun a => f₀.app d ((a, z.1.1.2), t₀)) hm.symm)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d)
        ((z.1.1.2, t₀) : (L ⊗ T₀).obj d)).symm
    · refine ((dif_neg hU).trans (dif_neg hm)).trans ?_
      rw [hinj d ((hR d z hU hm).choose_spec.trans ht.symm)]
  refine ⟨{ app := fun d => ↾(val d), naturality := fun d d' θ => ?_ },
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_,
    fun d x l t hx => hv₁ d _ l.2, fun d w t hx => hv₀ d _ t rfl,
    fun d x l t hx hm => hvm d _ hm⟩
  swap
  · change q.app d (val d z) = v.app d z.1.1
    by_cases hU : z.1.1.2 ∈ U.obj d
    · rw [hv₁ d z hU]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hq₁ d)
        (((z.1.1.1, ⟨_, hU⟩), z.1.2) : ((P ⊗ (U : SSet.{u})) ⊗ T).obj d)
    by_cases hm : z.1.1.1 = (SSet.const m : L ⟶ P).app d z.1.1.2
    · rw [hvm d z hm]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hqB d) z.1.1.2 :).trans ?_
      exact congrArg (fun a => v.app d (a, z.1.1.2)) hm.symm
    · obtain ⟨t₀, ht⟩ := hR d z hU hm
      rw [hv₀ d z t₀ ht]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hq₀ d)
        ((z.1.1, t₀) : ((P ⊗ L) ⊗ T₀).obj d)
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  change val d' ((R : SSet.{u}).map θ z) = V.map θ (val d z)
  by_cases hU : z.1.1.2 ∈ U.obj d
  · have hU' : ((R : SSet.{u}).map θ z).1.1.2 ∈ U.obj d' := U.map θ hU
    rw [hv₁ d z hU, hv₁ d' _ hU']
    exact NatTrans.naturality_apply f₁ θ
      (((z.1.1.1, ⟨_, hU⟩), z.1.2) : ((P ⊗ (U : SSet.{u})) ⊗ T).obj d)
  by_cases hm : z.1.1.1 = (SSet.const m : L ⟶ P).app d z.1.1.2
  · rw [hvm d z hm, hvm d' _ ((congrArg (P.map θ) hm).trans
      (NatTrans.naturality_apply (SSet.const m : L ⟶ P) θ z.1.1.2).symm)]
    exact NatTrans.naturality_apply B θ z.1.1.2
  · obtain ⟨t₀, ht⟩ := hR d z hU hm
    rw [hv₀ d z t₀ ht, hv₀ d' ((R : SSet.{u}).map θ z) (T₀.map θ t₀)
      ((NatTrans.naturality_apply i θ t₀).trans (congrArg (T.map θ) ht))]
    exact NatTrans.naturality_apply f₀ θ ((z.1.1, t₀) : ((P ⊗ L) ⊗ T₀).obj d)

/-! ### The square on the parameters -/

section Square

variable {P Y : SSet.{u}} (Φ : Sq.{u} ⊗ Y ⟶ Y)

/-- The square on the parameters with a first factor kept. -/
abbrev onSecond : Sq.{u} ⊗ (P ⊗ Y) ⟶ P ⊗ Y :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ Φ)

/-- The square on families of parameters. -/
abbrev onFamilies (W T : SSet.{u}) (Ψ : Sq.{u} ⊗ W ⟶ W) : Sq.{u} ⊗ (W ⊗ T) ⟶ W ⊗ T :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ Ψ) (snd _ _ ≫ snd _ _)

end Square

/-! ### The extension -/

variable {D E V : SSet.{u}} (t₀ : D ⟶ E) (p : E ⟶ NFin.{u}) {q : V ⟶ NFin.{u}}
  (σ : (Δ[0] : SSet.{u}) ⟶ D)

/-- The fine arrows that use only `S`, over the targets. -/
abbrev overTargets (S : Set ℕ) : (fineUsing (t₀ ≫ p) σ S : SSet.{u}) ⟶ D :=
  (fineUsing (t₀ ≫ p) σ S).ι ≫ altSlice.forget (σ ≫ 𝟙 D)

/-- The classes on fine arrows. -/
abbrev IsAction (q : V ⟶ NFin.{u}) {L : SSet.{u}} (f : L ⟶ D)
    (g : nerve SmallFamily.{u} ⊗ L ⟶ V) : Prop :=
  IsPointedAction q (inertOver p (f ≫ t₀)) Set.univ g

variable {t₀ p σ}

/-- Parts of fewer members are smaller. -/
theorem fineUsing_mono {t : D ⟶ NFin.{u}} {σ : (Δ[0] : SSet.{u}) ⟶ D} {S S' : Set ℕ}
    (h : S ⊆ S') : fineUsing t σ S ≤ fineUsing t σ S' :=
  fun _ _ hx i => ⟨(hx i).1, (hx i).2.mono h⟩

/-- An edge that is sent to a family with coCartesian legs, seen along the legs. -/
theorem isCoCartesianEdge_of_corners (hq : IsSymmetricMonoidal q) {W : SSet.{u}}
    (G : Sq.{u} ⊗ W ⟶ V) (w : W _⦋1⦌)
    (hΨ : ∃ Ψ : Fin 2 × Fin 2 ⥤ FinPtd.{u}, CoherentNerve.squareNerveMap Ψ =
      lift (𝟙 _) (SSet.const (W.δ 0 w)) ≫ G ≫ q ∧ IsCovering (top Ψ) (down Ψ) (rightSide Ψ))
    (hside : ∀ (a b : Fin 2 × Fin 2) (h : a ≤ b) (z : W _⦋0⦌),
      IsCoCartesianEdge q (G.app _ (sideAt h z)))
    (hA : IsCoCartesianEdge q ((atCorner (1, 0) W ≫ G).app _ w))
    (hB : IsCoCartesianEdge q ((atCorner (0, 1) W ≫ G).app _ w)) :
    IsCoCartesianEdge q ((atCorner (0, 0) W ≫ G).app _ w) := by
  obtain ⟨Ψ, hΨ, ⟨hi₁, hi₂, -⟩, hcov, -⟩ := hΨ
  have hp := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let v : Fin 2 × Fin 2 → W _⦋0⦌ → V _⦋0⦌ := fun a z =>
    G.app _ ((unitSquareVertex a.1 a.2, z) : (Sq.{u} ⊗ W) _⦋0⦌)
  -- an edge of the square against an edge of the parameters
  have hmov : ∀ (a : Fin 2 × Fin 2) (i : Fin 2),
      V.δ i ((atCorner a W ≫ G).app _ w) = v a (W.δ i w) := fun a i => by
    refine (δ_naturality_apply (atCorner a W ≫ G) i w).symm.trans ?_
    refine congrArg (G.app _) (Prod.ext (Prod.ext ?_ ?_) rfl) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  let e : ∀ a, Edge (v a (W.δ 1 w)) (v a (W.δ 0 w)) := fun a =>
    Edge.mk ((atCorner a W ≫ G).app _ w) (hmov a 1) (hmov a 0)
  have hv0 : q.app _ (v (0, 0) (W.δ 0 w)) = NFin.pt (Ψ.obj (0, 0)).card := by
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app hΨ (op ⦋0⦌))
      (unitSquareVertex (0 : Fin 2) (0 : Fin 2))).trans ?_).symm.trans ?_
    · exact congrArg (fun z => (G ≫ q).app (op ⦋0⦌) ((unitSquareVertex (0 : Fin 2) (0 : Fin 2)), z))
        (const_app_zero _ (unitSquareVertex.{u} (0 : Fin 2) (0 : Fin 2)))
    · exact ComposableArrows.ext₀ rfl
  refine isCoCartesianEdge_of_legs hq (e (0, 0)) hv0 fun i => ?_
  have key : ∀ (a : Fin 2 × Fin 2) (ha : (0, 0) ≤ a), Ψ.map (homOfLE ha) i ≠ none →
      FinPtd.IsInert (Ψ.map (homOfLE ha)) → IsCoCartesianEdge q ((atCorner a W ≫ G).app _ w) →
      ∃ (m : ℕ) (φ : FinPtd.of.{u} (Ψ.obj (0, 0)).card ⟶ FinPtd.of m) (c : V _⦋0⦌)
        (g : Edge (v (0, 0) (W.δ 0 w)) c) (f : Edge (v (0, 0) (W.δ 1 w)) c), FinPtd.IsInert φ ∧
          φ i ≠ none ∧ IsCoCartesianEdge q g.edge ∧ q.app _ g.edge = ComposableArrows.mk₁ φ ∧
            Nonempty (Edge.CompStruct (e (0, 0)) g f) ∧ IsCoCartesianEdge q f.edge := by
    intro a ha hi hin hc
    have hend : ∀ (k : Fin 2) (z : W _⦋0⦌) (b : Fin 2 × Fin 2),
        b = (if k = 1 then (0, 0) else a) →
          V.δ k (G.app _ (sideAt ha z)) = v b z := by
      rintro k z _ rfl
      refine (δ_naturality_apply G k _).symm.trans (congrArg (G.app _) (Prod.ext (Prod.ext ?_ ?_)
        ?_))
      · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases k <;> fin_cases l <;> rfl
      · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases k <;> fin_cases l <;> rfl
      · fin_cases k
        exacts [W.δ_comp_σ_self_apply (0 : Fin 1) z, W.δ_comp_σ_succ_apply (0 : Fin 1) z]
    let g : ∀ z, Edge (v (0, 0) z) (v a z) := fun z =>
      Edge.mk (G.app _ (sideAt ha z)) (hend 1 z _ rfl) (hend 0 z _ rfl)
    let diag : (Sq.{u} ⊗ W) _⦋1⦌ := ((sideEdge ha).edge, w)
    have hd : ∀ (k : Fin 2) (b : Fin 2 × Fin 2), b = (if k = 1 then (0, 0) else a) →
        V.δ k (G.app _ diag) = v b (W.δ k w) := by
      rintro k _ rfl
      refine (δ_naturality_apply G k _).symm.trans (congrArg (G.app _) (Prod.ext (Prod.ext ?_ ?_)
        rfl)) <;>
        exact SSet.stdSimplex.ext _ _ fun l => by fin_cases k <;> fin_cases l <;> rfl
    let f : Edge (v (0, 0) (W.δ 1 w)) (v a (W.δ 0 w)) :=
      Edge.mk (G.app _ diag) (hd 1 _ rfl) (hd 0 _ rfl)
    have h₁ : Nonempty (Edge.CompStruct (e (0, 0)) (g (W.δ 0 w)) f) := by
      refine ⟨Edge.CompStruct.mk (G.app _ ((stdSimplex.triangle 0 0 a.1 le_rfl ha.1,
        stdSimplex.triangle 0 0 a.2 le_rfl ha.2), W.σ 1 w)) ?_ ?_ ?_⟩ <;>
        refine (δ_naturality_apply G _ _).symm.trans (congrArg (G.app _) (Prod.ext (Prod.ext
          (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
          (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)) ?_))
      · exact W.δ_comp_σ_succ_apply (1 : Fin 2) w
      · exact W.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl w
      · exact W.δ_comp_σ_self_apply (1 : Fin 2) w
    have h₂ : Nonempty (Edge.CompStruct (g (W.δ 1 w)) (e a) f) := by
      refine ⟨Edge.CompStruct.mk (G.app _ ((stdSimplex.triangle 0 a.1 a.1 ha.1 le_rfl,
        stdSimplex.triangle 0 a.2 a.2 ha.2 le_rfl), W.σ 0 w)) ?_ ?_ ?_⟩ <;>
        refine (δ_naturality_apply G _ _).symm.trans (congrArg (G.app _) (Prod.ext (Prod.ext
          (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
          (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)) ?_))
      · exact W.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) w
      · exact W.δ_comp_σ_self_apply (0 : Fin 2) w
      · exact W.δ_comp_σ_succ_apply (0 : Fin 2) w
    obtain ⟨s⟩ := h₂
    refine ⟨(Ψ.obj a).card, Ψ.map (homOfLE ha), _, g _, f, hin, hi, hside _ _ ha _, ?_, h₁,
      s.d₁ ▸ IsCoCartesianEdge.long_of_triangle hp s.simplex (s.d₂.symm ▸ hside _ _ ha _)
        (s.d₀.symm ▸ hc)⟩
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app hΨ (op ⦋1⦌))
      (sideEdge.{u} ha).edge).trans ?_).symm.trans
        (CoherentNerve.squareNerveMap_edge Ψ 0 0 a.1 a.2 ha.1 ha.2)
    exact congrArg (fun z => (G ≫ q).app (op ⦋1⦌) ((sideEdge.{u} ha).edge, z))
      (const_app_one _ (sideEdge.{u} ha).edge)
  rcases hcov i with hi | hi
  · exact key (1, 0) (by decide) hi hi₁ hA
  · exact key (0, 1) (by decide) hi hi₂ hB

/-- A square on which pointed actions are read: a deformation into two parts. -/
def IsReadingSquare (A B : Set ℕ)
    (Φ : Sq.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) ⟶
      (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})) : Prop :=
  atCorner (0, 0) _ ≫ Φ = 𝟙 _ ∧
    (∀ (T : Set ℕ) d (z : (Sq.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})).obj d),
      z.2.1 ∈ (fineUsing (t₀ ≫ p) σ T).obj d →
        (Φ.app d z).1 ∈ (fineUsing (t₀ ≫ p) σ T).obj d) ∧
    (∀ d (z : (Sq.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})).obj d),
      (∀ l, (CoherentNerve.squareVertices z.1 l).1 = 1) →
        (Φ.app d z).1 ∈ (fineUsing (t₀ ≫ p) σ A).obj d) ∧
    (∀ d (z : (Sq.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})).obj d),
      (∀ l, (CoherentNerve.squareVertices z.1 l).2 = 1) →
        (Φ.app d z).1 ∈ (fineUsing (t₀ ≫ p) σ B).obj d) ∧
    (∀ (a b : Fin 2 × Fin 2) (h : a ≤ b) y, IsCoCartesianEdge p
      ((Φ ≫ overTargets t₀ p σ _ ≫ t₀).app _ (sideAt h y))) ∧
    ∀ y, ∃ Ψ : Fin 2 × Fin 2 ⥤ FinPtd.{u}, CoherentNerve.squareNerveMap Ψ =
        lift (𝟙 _) (SSet.const y) ≫ Φ ≫ overTargets t₀ p σ _ ≫ t₀ ≫ p ∧
      IsCovering (top Ψ) (down Ψ) (rightSide Ψ)

variable {A B : Set ℕ}

/-- The corner goes into the two parts. -/
theorem IsReadingSquare.mem_of_corner {Φ : Sq.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) ⟶
    (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})} (hΦ : IsReadingSquare A B Φ)
    {d : SimplexCategoryᵒᵖ} (z : (Sq.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})).obj d)
    (hz : z.1 ∈ corner.obj d) :
    (Φ.app d z).1 ∈ (fineUsing (t₀ ≫ p) σ A ⊔ fineUsing (t₀ ≫ p) σ B).obj d := by
  by_cases h0 : (CoherentNerve.squareVertices z.1 0).1 = 1
  · exact Or.inl (hΦ.2.2.1 d z fun l => Fin.le_antisymm (Fin.le_last _)
      (h0 ▸ ((CoherentNerve.squareVertices z.1).monotone (Fin.zero_le l)).1))
  · refine Or.inr (hΦ.2.2.2.1 d z fun l => Fin.le_antisymm (Fin.le_last _) ?_)
    have h0' : (CoherentNerve.squareVertices z.1 0).1 = 0 :=
      ((Fin.forall_fin_two (p := fun r => r = 0 ∨ r = 1)).2
        ⟨Or.inl rfl, Or.inr rfl⟩ _).resolve_right h0
    refine le_trans (le_of_eq ?_) ((CoherentNerve.squareVertices z.1).monotone (Fin.zero_le l)).2
    by_contra hne
    exact hz 0 (Prod.ext h0' (by revert hne; generalize (CoherentNerve.squareVertices z.1 0).2 = r
                                 fin_cases r <;> simp))

/-- The image at a corner of an inert edge is inert. -/
theorem isCoCartesianEdge_at_corner (hp : InnerFibration p)
    {Φ : Sq.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) ⟶
      (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})} (hΦ : IsReadingSquare A B Φ)
    (a : Fin 2 × Fin 2) {l : (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) _⦋1⦌}
    (hl : IsCoCartesianEdge p ((overTargets t₀ p σ _ ≫ t₀).app _ l)) :
    IsCoCartesianEdge p ((atCorner a _ ≫ Φ ≫ overTargets t₀ p σ _ ≫ t₀).app _ l) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let Y : SSet.{u} := (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})
  let G : Sq.{u} ⊗ Y ⟶ E := Φ ≫ overTargets t₀ p σ _ ≫ t₀
  have ha : (0, 0) ≤ a := ⟨Fin.zero_le _, Fin.zero_le _⟩
  have h₀ : (atCorner (0, 0) Y ≫ G).app _ l = (overTargets t₀ p σ _ ≫ t₀).app _ l :=
    congrArg (fun k => (k ≫ overTargets t₀ p σ _ ≫ t₀).app (op ⦋1⦌) l) hΦ.1
  let diag : (Sq.{u} ⊗ Y) _⦋1⦌ := ((sideEdge ha).edge, l)
  let t₁ : (Sq.{u} ⊗ Y) _⦋2⦌ :=
    ((stdSimplex.triangle 0 0 a.1 le_rfl ha.1, stdSimplex.triangle 0 0 a.2 le_rfl ha.2), Y.σ 1 l)
  let t₂ : (Sq.{u} ⊗ Y) _⦋2⦌ :=
    ((stdSimplex.triangle 0 a.1 a.1 ha.1 le_rfl, stdSimplex.triangle 0 a.2 a.2 ha.2 le_rfl),
      Y.σ 0 l)
  have hf : ∀ (k : Fin 3) (t : (Sq.{u} ⊗ Y) _⦋2⦌) (e : (Sq.{u} ⊗ Y) _⦋1⦌),
      (Sq.{u} ⊗ Y).δ k t = e → E.δ k (G.app _ t) = G.app _ e := fun k t e h =>
    (δ_naturality_apply G k t).symm.trans (congrArg (G.app _) h)
  have hd₁ : IsCoCartesianEdge p (G.app _ diag) := by
    have e₂ := hf 2 t₁ ((atCorner (0, 0) Y).app _ l) (Prod.ext (Prod.ext
      (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
      (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl))
        (Y.δ_comp_σ_succ_apply (1 : Fin 2) l))
    have e₁ := hf 1 t₁ diag (Prod.ext (Prod.ext
      (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
      (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl))
        (Y.δ_comp_σ_self_apply (1 : Fin 2) l))
    have e₀ := hf 0 t₁ (sideAt ha (Y.δ 0 l)) (Prod.ext (Prod.ext
      (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
      (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl))
        (Y.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl l))
    rw [← e₁]
    refine IsCoCartesianEdge.long_of_triangle hp _ (e₂.symm ▸ ?_) (e₀.symm ▸ hΦ.2.2.2.2.1 _ _ ha _)
    exact (congrArg (IsCoCartesianEdge p) h₀).mpr hl
  have e₂ := hf 2 t₂ (sideAt ha (Y.δ 1 l)) (Prod.ext (Prod.ext
    (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
    (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl))
      (Y.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) l))
  have e₁ := hf 1 t₂ diag (Prod.ext (Prod.ext
    (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
    (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl))
      (Y.δ_comp_σ_succ_apply (0 : Fin 2) l))
  have e₀ := hf 0 t₂ ((atCorner a Y).app _ l) (Prod.ext (Prod.ext
    (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
    (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl))
      (Y.δ_comp_σ_self_apply (0 : Fin 2) l))
  exact (congrArg (IsCoCartesianEdge p) e₀).mp (IsCoCartesianEdge.second_of_triangle hp _
    (e₂.symm ▸ hΦ.2.2.2.2.1 _ _ ha _) (e₁.symm ▸ hd₁))

/-- The edges of the square. -/
theorem exists_sideEdge_eq (c : Sq.{u} _⦋1⦌) :
    ∃ a b, ∃ hab : a ≤ b, (sideEdge.{u} (a := a) (b := b) hab).edge = c :=
  ⟨(stdSimplex.asOrderHom c.1 0, stdSimplex.asOrderHom c.2 0),
    (stdSimplex.asOrderHom c.1 1, stdSimplex.asOrderHom c.2 1),
    ⟨(stdSimplex.asOrderHom c.1).monotone (Fin.zero_le _),
      (stdSimplex.asOrderHom c.2).monotone (Fin.zero_le _)⟩,
    Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)⟩


/-- The union of the parts on `A` and on `B`. -/
abbrev unionPart (t₀ : D ⟶ E) (p : E ⟶ NFin.{u}) (σ : (Δ[0] : SSet.{u}) ⟶ D) (A B : Set ℕ) :
    (Squares.cells (𝟙 D) σ).Subcomplex :=
  fineUsing (t₀ ≫ p) σ A ⊔ fineUsing (t₀ ≫ p) σ B

/-- The union of the parts, among the fine arrows that use only `A ∪ B`. -/
abbrev unionIn (t₀ : D ⟶ E) (p : E ⟶ NFin.{u}) (σ : (Δ[0] : SSet.{u}) ⟶ D) (A B : Set ℕ) :
    (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}).Subcomplex :=
  (unionPart t₀ p σ A B).preimage (fineUsing (t₀ ≫ p) σ (A ∪ B)).ι

/-- The union of the parts lies in the fine arrows that use only `A ∪ B`. -/
theorem unionPart_le : unionPart t₀ p σ A B ≤ fineUsing (t₀ ≫ p) σ (A ∪ B) :=
  sup_le (fineUsing_mono Set.subset_union_left) (fineUsing_mono Set.subset_union_right)

/-- The module line. -/
abbrev moduleVertex : (nerve SmallFamily.{u}) _⦋0⦌ := nerveEquiv.symm smallModule.{u}

/-- The indices of the values. -/
abbrev targetIndex (t₀ : D ⟶ E) (p : E ⟶ NFin.{u}) (σ : (Δ[0] : SSet.{u}) ⟶ D) (S : Set ℕ) :
    nerve SmallFamily.{u} ⊗ (fineUsing (t₀ ≫ p) σ S : SSet.{u}) ⟶ NFin.{u} :=
  nerve SmallFamily.{u} ◁ overTargets t₀ p σ S ≫
    nerve SmallFamily.{u} ◁ t₀ ≫ smashProj smallEnvelope p

/-- The index at the module line. -/
theorem moduleLine_targetIndex (S : Set ℕ) :
    lift (SSet.const moduleVertex) (𝟙 _) ≫ targetIndex t₀ p σ S =
      overTargets t₀ p σ S ≫ t₀ ≫ p := by
  refine Eq.trans ?_
    (congrArg (fun k => overTargets t₀ p σ S ≫ t₀ ≫ k) (smallModule_comp_smashProj p))
  exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The parameters on which values are given, under the square. -/
abbrev givenParams (t₀ : D ⟶ E) (p : E ⟶ NFin.{u}) (σ : (Δ[0] : SSet.{u}) ⟶ D) (A B : Set ℕ)
    {T₀ T : SSet.{u}} (i : T₀ ⟶ T) :
    ((nerve SmallFamily.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})) ⊗ T).Subcomplex :=
  (Squares.pointedParams moduleVertex (unionIn t₀ p σ A B)).unionProd (Subcomplex.range i)

variable {Φ : Sq.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) ⟶
  (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})} {T₀ T : SSet.{u}} {i : T₀ ⟶ T}

/-- The square keeps the given parameters and takes the cospan to them. -/
theorem range_square_le (hΦ : IsReadingSquare A B Φ) :
    Subcomplex.range ((corner.{u}.unionProd (givenParams t₀ p σ A B i)).ι ≫
      onFamilies _ T (onSecond Φ)) ≤ givenParams t₀ p σ A B i := by
  rintro d _ ⟨⟨⟨c, ⟨⟨x, l⟩, s⟩⟩, hz⟩, rfl⟩
  rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hz with h | h
  · rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h | h
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h | h
    · refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)
      exact h.imp (hΦ.2.1 A d (c, l)) (hΦ.2.1 B d (c, l))
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)
  · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (hΦ.mem_of_corner (c, l) h))))

/-- **The given values are coCartesian along the square.** -/
theorem isCoCartesianEdge_givenValues (hΦ : IsReadingSquare A B Φ) [Mono i] {B₀ : E ⟶ V}
    (hBc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (B₀.app _ e))
    {f₀ : (nerve SmallFamily.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})) ⊗ T₀ ⟶ V}
    {f₁ : (nerve SmallFamily.{u} ⊗ (unionPart t₀ p σ A B : SSet.{u})) ⊗ T ⟶ V}
    (hP₀ : ∀ t, IsAction t₀ p q (overTargets t₀ p σ (A ∪ B)) (lift (𝟙 _) (SSet.const t) ≫ f₀))
    (hP₁ : ∀ t, IsAction t₀ p q (overTargets t₀ p σ A)
          (nerve SmallFamily.{u} ◁ Subcomplex.homOfLE le_sup_left ≫
            lift (𝟙 _) (SSet.const t) ≫ f₁) ∧
        IsAction t₀ p q (overTargets t₀ p σ B)
          (nerve SmallFamily.{u} ◁ Subcomplex.homOfLE le_sup_right ≫
            lift (𝟙 _) (SSet.const t) ≫ f₁))
    (φ : (givenParams t₀ p σ A B i : SSet.{u}) ⟶ V)
    (hφ₁ : ∀ d x (l : (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}).obj d)
      (hl : l.1 ∈ (unionPart t₀ p σ A B).obj d) t hx,
        φ.app d ⟨((x, l), t), hx⟩ = f₁.app d ((x, ⟨l.1, hl⟩), t))
    (hφ₀ : ∀ d w t hx, φ.app d ⟨(w, i.app d t), hx⟩ = f₀.app d (w, t))
    (hφm : ∀ d x l t hx, x = (SSet.const moduleVertex : _ ⟶ nerve SmallFamily.{u}).app d l →
      φ.app d ⟨((x, l), t), hx⟩ = (overTargets t₀ p σ (A ∪ B) ≫ t₀ ≫ B₀).app d l)
    (a b : Fin 2 × Fin 2) (hab : a ≤ b) (x : (nerve SmallFamily.{u}) _⦋0⦌)
    (y : (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) _⦋0⦌) (s : T _⦋0⦌)
    (hz : (((nerve SmallFamily.{u}).σ 0 x, Φ.app _ (sideAt hab y)), T.σ 0 s) ∈
      (givenParams t₀ p σ A B i).obj (op ⦋1⦌)) :
    IsCoCartesianEdge q (φ.app _ ⟨_, hz⟩) := by
  have hN : IsCoCartesianEdge p ((overTargets t₀ p σ (A ∪ B) ≫ t₀).app _
      (Φ.app _ (sideAt hab y))) := hΦ.2.2.2.2.1 a b hab y
  generalize Φ.app _ (sideAt hab y) = l at hz hN ⊢
  have hx' : IsCoCartesianEdge moduleEnvelope
      ((smallInclusion ≫ nerveMap splitInclusion).app _ ((nerve SmallFamily.{u}).σ 0 x)) := by
    rw [σ_naturality_apply]
    exact isCoCartesianEdge_σ (p := moduleEnvelope.{u}) (innerFibration_nerveMap _) _
  generalize (nerve SmallFamily.{u}).σ 0 x = x' at hz hx'
  rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hz with ⟨t', ht⟩ | hx
  · have hs : t' = T₀.σ 0 (T₀.δ 0 t') := (mono_iff_injective (i.app _)).1 inferInstance (by
      rw [σ_naturality_apply, δ_naturality_apply]
      refine ht.trans ?_
      rw [ht]
      exact (congrArg (T.σ 0) (T.δ_comp_σ_self_apply (0 : Fin 1) s)).symm)
    have key : ∀ (s' : T _⦋1⦌), i.app (op ⦋1⦌) t' = s' → ∀ hz', IsCoCartesianEdge q
        (φ.app (op ⦋1⦌) ⟨((x', l), s'), hz'⟩) := by
      rintro _ rfl hz'
      refine (congrArg (IsCoCartesianEdge q) (hφ₀ (op ⦋1⦌) (x', l) t' hz')).mpr ?_
      refine (congrArg (IsCoCartesianEdge q) ?_).mp ((hP₀ (T₀.δ 0 t')).1 x' l hN hx')
      exact congrArg (fun r => f₀.app (op ⦋1⦌) ((x', l), r))
        ((const_app_one (T₀.δ 0 t') x').trans hs.symm)
    exact key _ ht hz
  · rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with hl | hm
    · refine (congrArg (IsCoCartesianEdge q) ((hφ₁ _ x' l hl _ hz).trans (congrArg
        (fun r => f₁.app (op ⦋1⦌) ((x', (⟨l.1, hl⟩ : (unionPart t₀ p σ A B : SSet.{u}) _⦋1⦌)), r))
        (const_app_one s x').symm))).mpr ?_
      rcases hl with hl | hl
      · exact (hP₁ s).1.1 x' ⟨_, hl⟩ hN hx'
      · exact (hP₁ s).2.1 x' ⟨_, hl⟩ hN hx'
    · exact (congrArg (IsCoCartesianEdge q) (hφm _ x' l _ hz (Squares.const_app_eq hm l))).mpr
        (hBc _ hN)

/-- The indices of the square at a vertex. -/
theorem exists_square_index (hΦ : IsReadingSquare A B Φ)
    (w : (nerve SmallFamily.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})) _⦋0⦌) :
    ∃ Ψ : Fin 2 × Fin 2 ⥤ FinPtd.{u}, CoherentNerve.squareNerveMap Ψ =
      lift (𝟙 _) (SSet.const w) ≫ onSecond Φ ≫ targetIndex t₀ p σ (A ∪ B) ∧
      IsCovering (top Ψ) (down Ψ) (rightSide Ψ) := by
  obtain ⟨Ψ, hΨ, hcov⟩ := hΦ.2.2.2.2.2 w.2
  refine ⟨_, (squareNerveMap_smashWith smallEnvelope w.1
    (lift (𝟙 _) (SSet.const w.2) ≫ Φ ≫ overTargets t₀ p σ _ ≫ t₀) p Ψ
    (by simpa only [Category.assoc] using hΨ)).trans ?_,
    isCovering_smashWith (nerveEquiv (smallEnvelope.app _ w.1)) hcov⟩
  exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Families extend from the cospan of the square. -/
theorem hasMarkedExtensions_square [Quasicategory D] (hq : IsSymmetricMonoidal q)
    (hΦ : IsReadingSquare A B Φ)
    (Q : ((nerve SmallFamily.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})) ⊗ T).Subcomplex) :
    HasMarkedExtensions q (corner.unionProd Q) (markProd Set.univ ∅)
      (Sq.{u} ◁ fst _ _ ≫ onSecond Φ ≫ targetIndex t₀ p σ (A ∪ B)) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (Squares.cells (𝟙 D) σ) := InfinityCat.altSlice.quasicategory _
  have : Quasicategory (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) :=
    SSet.quasicategory_fullSubcomplex _
  have := quasicategory_tensorObj (nerve SmallFamily.{u})
    (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})
  refine hasMarkedExtensions_of_forall_vertex hq.isCoCartesianFibration (fun w => ?_) Q (fst _ _)
  obtain ⟨Ψ, hΨ, hcov⟩ := exists_square_index hΦ w
  rw [← hΨ]
  have := hq
  refine isStablyExtendable_corner hcov.1.1 hcov.1.2.1 hcov.1.2.2 hcov.2.1 fun z => ?_
  refine Iff.trans (iff_of_eq (congrArg (fun k : Ψ.obj (0, 0) ⟶ Ψ.obj (1, 1) => k z ≠ none) ?_))
    (hcov.2.2 z)
  rw [← Functor.map_comp]
  exact congrArg Ψ.map (Subsingleton.elim _ _)

/-- **The class is seen along the two legs.** -/
theorem isAction_of_square (hq : IsSymmetricMonoidal q) (hp : InnerFibration p)
    (hΦ : IsReadingSquare A B Φ)
    (G : Sq.{u} ⊗ (nerve SmallFamily.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})) ⟶ V)
    (hG : G ≫ q = onSecond Φ ≫ targetIndex t₀ p σ (A ∪ B))
    (hside : ∀ (a b : Fin 2 × Fin 2) (h : a ≤ b) z, IsCoCartesianEdge q (G.app _ (sideAt h z)))
    (f : nerve SmallFamily.{u} ⊗ (unionPart t₀ p σ A B : SSet.{u}) ⟶ V)
    (hfA : IsAction t₀ p q (overTargets t₀ p σ A)
      (nerve SmallFamily.{u} ◁ Subcomplex.homOfLE le_sup_left ≫ f))
    (hfB : IsAction t₀ p q (overTargets t₀ p σ B)
      (nerve SmallFamily.{u} ◁ Subcomplex.homOfLE le_sup_right ≫ f))
    (hleg : ∀ (a : Fin 2 × Fin 2), a ≠ (0, 0) → ∀ (x : (nerve SmallFamily.{u}) _⦋1⦌)
      (l : (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) _⦋1⦌) hl,
        (atCorner a _ ≫ G).app _ (x, l) =
          f.app _ (x, ⟨(Φ.app _ ((atCorner a _).app _ l)).1, hl⟩)) :
    IsAction t₀ p q (overTargets t₀ p σ (A ∪ B)) (atCorner (0, 0) _ ≫ G) := by
  have hΨ : ∀ w, ∃ Ψ : Fin 2 × Fin 2 ⥤ FinPtd.{u}, CoherentNerve.squareNerveMap Ψ =
      lift (𝟙 _) (SSet.const w) ≫ G ≫ q ∧ IsCovering (top Ψ) (down Ψ) (rightSide Ψ) := fun w => by
    rw [hG]
    exact exists_square_index hΦ w
  have hA : ∀ l, (Φ.app (op ⦋1⦌) ((atCorner (1, 0) _).app _ l)).1 ∈
      (fineUsing (t₀ ≫ p) σ A).obj _ := fun l => hΦ.2.2.1 _ _ fun _ => rfl
  have hB : ∀ l, (Φ.app (op ⦋1⦌) ((atCorner (0, 1) _).app _ l)).1 ∈
      (fineUsing (t₀ ≫ p) σ B).obj _ := fun l => hΦ.2.2.2.1 _ _ fun _ => rfl
  refine ⟨fun x l hl hx => ?_, fun x hx l _ => ?_⟩
  · refine isCoCartesianEdge_of_corners hq G (x, l) (hΨ _) hside ?_ ?_
    · rw [hleg _ (by decide) x l (Or.inl (hA l))]
      exact hfA.1 x ⟨_, hA l⟩ (isCoCartesianEdge_at_corner hp hΦ (1, 0) hl) hx
    · rw [hleg _ (by decide) x l (Or.inr (hB l))]
      exact hfB.1 x ⟨_, hB l⟩ (isCoCartesianEdge_at_corner hp hΦ (0, 1) hl) hx
  · refine isCoCartesianEdge_of_corners hq G _ (hΨ _) hside ?_ ?_
    · rw [hleg _ (by decide) _ l (Or.inl (hA l))]
      exact hfA.2 x hx ⟨_, hA l⟩ trivial
    · rw [hleg _ (by decide) _ l (Or.inr (hB l))]
      exact hfB.2 x hx ⟨_, hB l⟩ trivial

/-- The given values. -/
theorem exists_givenValues [Mono i] {B₀ : E ⟶ V} (hB : B₀ ≫ q = p)
    (f₀ : (nerve SmallFamily.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})) ⊗ T₀ ⟶ V)
    (f₁ : (nerve SmallFamily.{u} ⊗ (unionPart t₀ p σ A B : SSet.{u})) ⊗ T ⟶ V)
    (h₀q : f₀ ≫ q = fst _ _ ≫ targetIndex t₀ p σ (A ∪ B))
    (h₁q : f₁ ≫ q = fst _ _ ≫ nerve SmallFamily.{u} ◁ Subcomplex.homOfLE unionPart_le ≫
      targetIndex t₀ p σ (A ∪ B))
    (hc : (nerve SmallFamily.{u} ◁ Subcomplex.homOfLE unionPart_le) ▷ T₀ ≫ f₀ = _ ◁ i ≫ f₁)
    (hm₀ : lift (SSet.const moduleVertex) (𝟙 _) ▷ T₀ ≫ f₀ =
      fst _ _ ≫ overTargets t₀ p σ (A ∪ B) ≫ t₀ ≫ B₀)
    (hm₁ : lift (SSet.const moduleVertex) (𝟙 _) ▷ T ≫ f₁ =
      fst _ _ ≫ Subcomplex.homOfLE unionPart_le ≫ overTargets t₀ p σ (A ∪ B) ≫ t₀ ≫ B₀) :
    ∃ φ : (givenParams t₀ p σ A B i : SSet.{u}) ⟶ V,
      φ ≫ q = Subcomplex.ι _ ≫ fst _ _ ≫ targetIndex t₀ p σ (A ∪ B) ∧
      (∀ d x (l : (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}).obj d)
        (hl : l.1 ∈ (unionPart t₀ p σ A B).obj d) t hx,
          φ.app d ⟨((x, l), t), hx⟩ = f₁.app d ((x, ⟨l.1, hl⟩), t)) ∧
      (∀ d w t hx, φ.app d ⟨(w, i.app d t), hx⟩ = f₀.app d (w, t)) ∧
      ∀ d x l t hx, x = (SSet.const moduleVertex : _ ⟶ nerve SmallFamily.{u}).app d l →
        φ.app d ⟨((x, l), t), hx⟩ = (overTargets t₀ p σ (A ∪ B) ≫ t₀ ≫ B₀).app d l := by
  let toU : (unionIn t₀ p σ A B : SSet.{u}) ⟶ (unionPart t₀ p σ A B : SSet.{u}) :=
    Subcomplex.lift ((unionIn t₀ p σ A B).ι ≫ Subcomplex.ι _)
      (by rintro d _ ⟨z, rfl⟩; exact z.2)
  obtain ⟨φ, hφq, hφ₁, hφ₀, hφm⟩ := exists_glued_values moduleVertex (unionIn t₀ p σ A B) i
    (overTargets t₀ p σ (A ∪ B) ≫ t₀ ≫ B₀) ((nerve SmallFamily.{u} ◁ toU) ▷ T ≫ f₁) f₀
    (by
      refine Eq.trans ?_ ((congrArg ((nerve SmallFamily.{u} ◁ toU) ▷ T₀ ≫ ·) hc).trans ?_) <;>
        exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    hm₀
    (by
      refine Eq.trans ?_ ((congrArg (toU ▷ T ≫ ·) hm₁).trans ?_) <;>
        exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    q (targetIndex t₀ p σ (A ∪ B)) h₀q
    (by
      refine Eq.trans ?_ ((congrArg ((nerve SmallFamily.{u} ◁ toU) ▷ T ≫ ·) h₁q).trans ?_) <;>
        exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    (by simp only [moduleLine_targetIndex, Category.assoc, hB])
  exact ⟨φ, hφq, fun d x l hl t hx => hφ₁ d x ⟨l, hl⟩ t hx, hφ₀, hφm⟩

/-- The family on the whole square. -/
theorem exists_squareFamily [Quasicategory D] (hq : IsSymmetricMonoidal q)
    (hΦ : IsReadingSquare A B Φ)
    (φ : (givenParams t₀ p σ A B i : SSet.{u}) ⟶ V)
    (hφq : φ ≫ q = Subcomplex.ι _ ≫ fst _ _ ≫ targetIndex t₀ p σ (A ∪ B))
    (hφc : ∀ (a b : Fin 2 × Fin 2) (hab : a ≤ b) (x : (nerve SmallFamily.{u}) _⦋0⦌)
      (y : (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) _⦋0⦌) (s : T _⦋0⦌)
      (hz : (((nerve SmallFamily.{u}).σ 0 x, Φ.app _ (sideAt hab y)), T.σ 0 s) ∈
        (givenParams t₀ p σ A B i).obj (op ⦋1⦌)), IsCoCartesianEdge q (φ.app _ ⟨_, hz⟩)) :
    ∃ F : Sq.{u} ⊗ ((nerve SmallFamily.{u} ⊗
        (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})) ⊗ T) ⟶ V,
      F ≫ q = Sq.{u} ◁ fst _ _ ≫ onSecond Φ ≫ targetIndex t₀ p σ (A ∪ B) ∧
      (∀ (a b : Fin 2 × Fin 2) (h : a ≤ b) z, IsCoCartesianEdge q (F.app _ (sideAt h z))) ∧
      (∀ d z (hz : z ∈ (givenParams t₀ p σ A B i).obj d),
        (atCorner (0, 0) _ ≫ F).app d z = φ.app d ⟨z, hz⟩) ∧
      ∀ d (c : Sq.{u}.obj d), c ∈ corner.obj d → ∀ x l t
        (hz : ((x, Φ.app d (c, l)), t) ∈ (givenParams t₀ p σ A B i).obj d),
          F.app d (c, ((x, l), t)) = φ.app d ⟨((x, Φ.app d (c, l)), t), hz⟩ := by
  obtain ⟨F, hFr, hFq, hFc⟩ := hasMarkedExtensions_square hq hΦ (givenParams t₀ p σ A B i)
    (Subcomplex.lift _ (range_square_le hΦ) ≫ φ)
    (by
      rw [Category.assoc, hφq, Subcomplex.lift_ι_assoc]
      exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    (by
      rintro ⟨⟨c, w⟩, hz⟩ (⟨-, w', hw⟩ | h)
      · obtain rfl : w = _ := hw
        obtain ⟨⟨x, y⟩, s⟩ := w'
        obtain ⟨a, b, hab, rfl⟩ := exists_sideEdge_eq c
        exact hφc a b hab x y s _
      · exact absurd h.1 (Set.notMem_empty _))
  refine ⟨F, hFq, fun a b h z => hFc _ (Or.inl ⟨Set.mem_univ _, _, rfl⟩), fun d z hz => ?_,
    fun d c hc x l t hz => ?_⟩
  · have hz' : (atCorner (0, 0) _).app d z ∈
        (corner.unionProd (givenParams t₀ p σ A B i)).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hz)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hFr d) ⟨_, hz'⟩ :).trans ?_
    exact congrArg (fun w => φ.app d w) (Subtype.ext (Prod.ext (Prod.ext rfl
      (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ.1 d) z.1.2 :)) rfl))
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hFr d)
      ⟨(c, ((x, l), t)), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hc)⟩ :)

/-- The family at a parameter is in the class. -/
theorem isAction_squareFamily (hq : IsSymmetricMonoidal q) (hp : InnerFibration p)
    (hΦ : IsReadingSquare A B Φ)
    (F : Sq.{u} ⊗ ((nerve SmallFamily.{u} ⊗
      (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})) ⊗ T) ⟶ V)
    (hFq : F ≫ q = Sq.{u} ◁ fst _ _ ≫ onSecond Φ ≫ targetIndex t₀ p σ (A ∪ B))
    (hFc : ∀ (a b : Fin 2 × Fin 2) (h : a ≤ b) z, IsCoCartesianEdge q (F.app _ (sideAt h z)))
    (f₁ : (nerve SmallFamily.{u} ⊗ (unionPart t₀ p σ A B : SSet.{u})) ⊗ T ⟶ V)
    (hFf : ∀ d (c : Sq.{u}.obj d), c ∈ corner.obj d → ∀ x l t hl,
      F.app d (c, ((x, l), t)) = f₁.app d ((x, ⟨(Φ.app d (c, l)).1, hl⟩), t))
    (s : T _⦋0⦌)
    (hA : IsAction t₀ p q (overTargets t₀ p σ A) (nerve SmallFamily.{u} ◁
      Subcomplex.homOfLE le_sup_left ≫ lift (𝟙 _) (SSet.const s) ≫ f₁))
    (hB : IsAction t₀ p q (overTargets t₀ p σ B) (nerve SmallFamily.{u} ◁
      Subcomplex.homOfLE le_sup_right ≫ lift (𝟙 _) (SSet.const s) ≫ f₁)) :
    IsAction t₀ p q (overTargets t₀ p σ (A ∪ B))
      (lift (𝟙 _) (SSet.const s) ≫ atCorner (0, 0) _ ≫ F) := by
  have e : lift (𝟙 _) (SSet.const s) ≫ atCorner (0, 0) _ ≫ F =
      atCorner (0, 0) _ ≫ Sq.{u} ◁ lift (𝟙 _) (SSet.const s) ≫ F :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl
  rw [e]
  refine isAction_of_square hq hp hΦ _ ?_ (fun a b h z => ?_) _ hA hB (fun a ha x l hl => ?_)
  · rw [Category.assoc, hFq]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl
  · refine (congrArg (IsCoCartesianEdge q) ?_).mp (hFc a b h (z, s))
    exact congrArg (fun r => F.app (op ⦋1⦌) ((sideEdge h).edge,
      ((nerve SmallFamily.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})).σ 0 z, r)))
      (const_app_one s (sideEdge.{u} h).edge).symm
  · exact hFf _ ((atCorner a (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})).app (op ⦋1⦌) l).1
      (fun _ => ha) x l _ hl

/-- A family that has the given values extends them. -/
theorem eq_of_givenValues {B' : (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}) ⟶ V}
    {f₀ : (nerve SmallFamily.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})) ⊗ T₀ ⟶ V}
    {f₁ : (nerve SmallFamily.{u} ⊗ (unionPart t₀ p σ A B : SSet.{u})) ⊗ T ⟶ V}
    (φ : (givenParams t₀ p σ A B i : SSet.{u}) ⟶ V)
    (hφ₁ : ∀ d x (l : (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}).obj d)
      (hl : l.1 ∈ (unionPart t₀ p σ A B).obj d) t hx,
        φ.app d ⟨((x, l), t), hx⟩ = f₁.app d ((x, ⟨l.1, hl⟩), t))
    (hφ₀ : ∀ d w t hx, φ.app d ⟨(w, i.app d t), hx⟩ = f₀.app d (w, t))
    (hφm : ∀ d x l t hx, x = (SSet.const moduleVertex : _ ⟶ nerve SmallFamily.{u}).app d l →
      φ.app d ⟨((x, l), t), hx⟩ = B'.app d l)
    (g : (nerve SmallFamily.{u} ⊗ (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})) ⊗ T ⟶ V)
    (hg : ∀ d z (hz : z ∈ (givenParams t₀ p σ A B i).obj d), g.app d z = φ.app d ⟨z, hz⟩) :
    (nerve SmallFamily.{u} ◁ Subcomplex.homOfLE unionPart_le) ▷ T ≫ g = f₁ ∧
      _ ◁ i ≫ g = f₀ ∧ lift (SSet.const moduleVertex) (𝟙 _) ▷ T ≫ g = fst _ _ ≫ B' := by
  refine ⟨SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_⟩
  · obtain ⟨⟨x, l⟩, s⟩ := z
    let l' : (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u}).obj d := ⟨l.1, unionPart_le d l.2⟩
    have hl : l' ∈ (unionIn t₀ p σ A B).obj d := l.2
    have hz : (((x, l'), s) : ((nerve SmallFamily.{u} ⊗
        (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})) ⊗ T).obj d) ∈
          (givenParams t₀ p σ A B i).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hl)))
    exact (hg d _ hz).trans (hφ₁ d x l' l.2 s hz)
  · obtain ⟨w, s⟩ := z
    exact (hg d _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ⟨s, rfl⟩))).trans
      (hφ₀ d w s _)
  · obtain ⟨l, s⟩ := z
    exact (hg d _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Squares.const_app_mem d l)))))).trans
      (hφm d _ l s _ rfl)

/-- **Pointed actions extend from two parts of the members.** -/
theorem hasExtensions_memberUnion [Quasicategory D] (hq : IsSymmetricMonoidal q) {B₀ : E ⟶ V}
    (hB : B₀ ≫ q = p)
    (hBc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (B₀.app _ e))
    (hp : InnerFibration p) (hΦ : IsReadingSquare A B Φ) :
    HasExtensions q (targetIndex t₀ p σ (A ∪ B))
      (nerve SmallFamily.{u} ◁ Subcomplex.homOfLE (unionPart_le (t₀ := t₀) (p := p) (σ := σ)))
      (IsAction t₀ p q (overTargets t₀ p σ (A ∪ B)))
      (fun g => IsAction t₀ p q (overTargets t₀ p σ A)
          (nerve SmallFamily.{u} ◁ Subcomplex.homOfLE le_sup_left ≫ g) ∧
        IsAction t₀ p q (overTargets t₀ p σ B)
          (nerve SmallFamily.{u} ◁ Subcomplex.homOfLE le_sup_right ≫ g))
      (lift (SSet.const moduleVertex) (𝟙 _)) (lift (SSet.const moduleVertex) (𝟙 _))
      (Subcomplex.homOfLE (unionPart_le (A := A) (B := B)))
      (overTargets t₀ p σ (A ∪ B) ≫ t₀ ≫ B₀) := by
  intro T₀ T i _ f₀ f₁ h₀q h₁q hc hm₀ hm₁ hP₀ hP₁
  obtain ⟨φ, hφq, hφ₁, hφ₀, hφm⟩ := exists_givenValues hB f₀ f₁ h₀q h₁q hc hm₀ hm₁
  obtain ⟨F, hFq, hFc, hF₀, hFf⟩ := exists_squareFamily hq hΦ φ hφq
    (isCoCartesianEdge_givenValues hΦ hBc hP₀ hP₁ φ hφ₁ hφ₀ hφm)
  obtain ⟨h₁, h₀, hm⟩ := eq_of_givenValues φ hφ₁ hφ₀ hφm (atCorner (0, 0) _ ≫ F) hF₀
  refine ⟨atCorner (0, 0) _ ≫ F, ?_, h₁, h₀, hm, fun s => ?_⟩
  · rw [Category.assoc, hFq]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact congrArg (fun l => (targetIndex t₀ p σ (A ∪ B)).app d (z.1.1, l))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ.1 d) z.1.2 :)
  refine isAction_squareFamily hq hp hΦ F hFq hFc f₁ (fun d c hc' x l t hl => ?_) s
    (hP₁ s).1 (hP₁ s).2
  have hl' : Φ.app d (c, l) ∈ (unionIn t₀ p σ A B).obj d := hl
  have hz : (((x, Φ.app d (c, l)), t) : ((nerve SmallFamily.{u} ⊗
      (fineUsing (t₀ ≫ p) σ (A ∪ B) : SSet.{u})) ⊗ T).obj d) ∈
        (givenParams t₀ p σ A B i).obj d :=
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hl')))
  exact (hFf d c hc' x l t hz).trans (hφ₁ d x (Φ.app d (c, l)) hl t hz)

end FieldTheoryResults.DefectTriple.MemberExtension

end
