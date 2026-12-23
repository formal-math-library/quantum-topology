import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.Colimit
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.ArrowCompact

/-!
# The legs of a colimit cocone built from a universal apex

The colimit cocone that an edge of extension out of a universal apex gives has as leg at a vertex
of the shape the composite of that edge with the leg of the universal cocone.

## Main results

* `InfinityCat.DGNerve.exists_isColimitCocone_legValue`: the colimit cocone and its legs.
* `InfinityCat.exists_isColimitCocone_derived_legValue`: in the derived infinity-category.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

open Canon.RelativeJoin

/-- The leg at a vertex of the cylinder of a simplex of the slim slice is the value of its
family there. -/
theorem slimSlice.yonedaEquiv_legEdge {K Y : SSet.{u}} {p : K ⟶ Y} {s : (slimSlice p) _⦋0⦌}
    {h : K ⊗ Δ[1] ⟶ Y} (hs : fst K Δ[0] ▷ Δ[1] ≫ h = slimSlice.cylinderMap s) (i : K _⦋0⦌) :
    SSet.yonedaEquiv (legEdge h i) = (slimSlice.family s).app (op ⦋0⦌) i := by
  have e : legEdge h i = lift (lift (const i) (const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫
      slimSlice.cylinderMap s := by
    rw [← hs, ← Category.assoc]
    refine congrArg (· ≫ h) ?_
    rw [lift_whiskerRight, lift_fst]
  rw [e, SSet.yonedaEquiv_comp]
  refine (slimSlice.cylinderMap_app s (a := ⦋1⦌) (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op i)
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 _)).trans ?_
  refine (congrArg (Y.map (collapse (a := ⦋1⦌) _ _).op)
    (NatTrans.naturality_apply (slimSlice.family s) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op i)).trans ?_
  refine (Y.map_comp_apply (joinMap 0 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op
    (collapse (a := ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 _)).op _).symm.trans
      (Eq.trans ?_ (Y.map_id_apply _ _))
  refine congrArg (fun f ↦ Y.map f ((slimSlice.family s).app (op ⦋0⦌) i)) ?_
  refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l ↦ ?_)))
  change Fin 2 at l
  show joinFun (n := 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
    (if l = 0 then left (m := 1) (n := 0) l else right (m := 1) (n := 0) 0) = l
  fin_cases l
  · exact (congrArg _ (if_pos rfl)).trans (joinFun_left _ _)
  · exact (congrArg _ (if_neg (by decide))).trans (joinFun_right _ _)

namespace DGNerve

open EnrichedDGCategory Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {P : Set C}
  {K : SSet.{max u v}} {p : K ⟶ (objectsIn k P : SSet.{max u v})} {T : C}
  {c : TopCocone (p ≫ (objectsIn k P).ι) T}

/-- An edge of extension out of a universal apex gives a colimit cocone whose legs are its
composites with the legs of the universal one. -/
theorem exists_isColimitCocone_legValue [Quasicategory (objectsIn k P : SSet.{max u v})]
    (hc : c.IsUniversal P) {R : C} (hR : R ∈ P) (y₀ : Simplex k C 1) (h₀ : y₀.obj 0 = T)
    (h₁ : y₀.obj 1 = R) {e : (hom (k := k) T R).X 0} (he : HEq (y₀.rawValue 0 0 1 Fin.elim0) e)
    (hext : ∀ V ∈ P, IsExtensionEdge e V) :
    ∃ (h : K ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v}))
      (x : (objectsIn k P : SSet.{max u v}) _⦋0⦌) (hh : IsColimitCocone h x),
      ι₀ ≫ h = p ∧ x.1.obj 0 = R ∧ ∀ i : K _⦋0⦌,
        HEq (legValue h hh.1 i) (comp (k := k) 0 0 0 (add_zero 0) e (c.leg i)) := by
  obtain ⟨s, hs⟩ := exists_of_tail (p := p) (c := c) y₀ h₀ fun j => by
    obtain rfl := Fin.fin_one_eq_zero j
    exact (congrArg (· ∈ P) h₁).mpr hR
  obtain ⟨h, hp, hh, hcyl⟩ := slimSlice.exists_isColimitCocone
    (isStronglyInitial_of_isExtensionEdge hc hext hs h₁ he)
  refine ⟨h, slimSlice.apex s, hh, hp,
    (congrFun (congrArg Simplex.obj hs.2.1) 0).symm.trans h₁, fun i => ?_⟩
  let F : Simplex k C (0 + 0 + 1) := ((slimSlice.family s).app (op ⦋0⦌) i).1
  have hF : IsThrough (c.simplex i) y₀ F := hs.2.2 0 i
  have hi : F.obj (joinLeft 0 0 0) = (c.simplex i).obj 0 :=
    congrFun (congrArg Simplex.obj hF.map_left) 0
  have hj : F.obj (joinRight 0 0 0) = R :=
    (congrFun (congrArg Simplex.obj hF.map_right) 0).trans h₁
  have key := TopCocone.valueAt_of_isThrough hF h₀ (0 : Fin (0 + 1)) (Fin.elim0 : Fin 0 → Fin 1)
    ⟨Fin.succ_pos _, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩ h₁ hi hj
  have hleg : HEq (legValue h hh.1 i) (F.valueAt (0 + 0) hi hj
      (fullTuple 0 (n := 0) (Fin.elim0 : Fin 0 → Fin 1))) := by
    rw [legValue, edgeValue]
    refine (valueAt_heq _ _ _ _).trans ((rawValue_heq (congrArg Subtype.val
      (slimSlice.yonedaEquiv_legEdge hcyl i)) rfl rfl rfl (c := Fin.elim0)
        fun _ => rfl).trans ?_)
    refine HEq.trans ?_ (valueAt_heq _ _ _ _).symm
    exact rawValue_heq rfl rfl (Fin.ext rfl) (Fin.ext rfl) fun r => r.elim0
  refine hleg.trans ((heq_of_eq key).trans (comp_heq rfl rfl rfl rfl rfl _ _ ?_ HEq.rfl))
  · refine (valueAt_heq _ _ _ _).trans (HEq.trans ?_ he)
    exact rawValue_heq rfl rfl rfl rfl fun r => r.elim0

end DGNerve

variable {A : Type u} [Category.{v} A] [Abelian A] {K : SSet.{max u v}}

open EnrichedDGCategory DGNerve in
/-- A universal apex and a monomorphic quasi-isomorphism from it to a fibrant complex give a
colimit cocone whose legs are the composites of that map with the legs of the universal one. -/
theorem exists_isColimitCocone_derived_legValue {p : K ⟶ derivedInfinityCategory A}
    {T : ChainComplex A ℤ} (c : TopCocone (p ≫ (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ))
      {x | IsFibrantComplex A (x.obj 0)}).ι) T)
    (hc : c.IsUniversal {M | IsFibrantComplex A M}) {R : ChainComplex A ℤ}
    (hR : IsFibrantComplex A R) (i : T ⟶ R) [Mono i] [QuasiIso i] :
    ∃ (h : K ⊗ Δ[1] ⟶ derivedInfinityCategory A) (x : (derivedInfinityCategory A) _⦋0⦌)
      (hh : IsColimitCocone h x), ι₀ ≫ h = p ∧ derivedUnderlying A x = R ∧ ∀ l : K _⦋0⦌,
        HEq (Simplex.legValue h hh.1 l) (comp (k := ℤ) 0 0 0 (add_zero 0)
          ((chainMapCycles A).map i).1 (c.leg l)) := by
  have : Quasicategory (objectsIn ℤ {M | IsFibrantComplex A M} : SSet.{max u v}) :=
    quasicategory_derivedInfinityCategory A
  let y₀ : Simplex ℤ (ChainComplex A ℤ) 1 := (nerveToDGNerve ℤ (ChainComplex A ℤ)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ ((chainMapCycles A).map i))
  exact exists_isColimitCocone_legValue (p := p) hc hR y₀ rfl rfl
    (heq_of_eq (y₀.rawValue_eq ⟨Fin.zero_le _, fun t => t.elim0, fun t => t.elim0,
      fun t => t.elim0⟩)) fun V hV => isExtensionEdge_of_mono_quasiIso i hV

end InfinityCat

end
