import Canon.AlgebraicGeometry.Shimura.SpecialSubvariety
import Canon.AlgebraicGeometry.Shimura.Datum.Adelic.Sanity

noncomputable section

open CategoryTheory IsDedekindDomain

local notation "𝔸f" => CommAlgCat.of ℚ (FiniteAdeleRing ℤ ℚ)

namespace ShimuraDatum.SpecialSubvarietySanity

open ShimuraDatum ShimuraDatum.AdelicSanity
open ShimuraDatum.ConnectedDatumSanity (trivQ trivialHom deligneHom_trivQ_eq)

/-- Two `h : 𝕊 → G_ℝ` with the same underlying morphism are equal. -/
theorem deligneHom_ext {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} {a b : DeligneHom G}
    (e : a.hom = b.hom) : a = b := by
  cases a; cases b; cases e; rfl

/-- Composing with `ι_ℝ` for `ι = 𝟙` changes nothing. -/
theorem comp_whiskerLeft_id {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
    (φ : AlgebraicTorus.deligneTorus ⋙ forget₂ CommGrpCat GrpCat ⟶ restrictScalarsReal ⋙ G) :
    φ ≫ Functor.whiskerLeft restrictScalarsReal (𝟙 G) = φ := by
  rw [Functor.whiskerLeft_id', Category.comp_id]

/-- Every `h : 𝕊 → 1` has the same underlying morphism. -/
theorem hom_eq_of_trivQ (a : DeligneHom trivQ)
    (φ : AlgebraicTorus.deligneTorus ⋙ forget₂ CommGrpCat GrpCat ⟶ restrictScalarsReal ⋙ trivQ) :
    a.hom = φ :=
  congrArg DeligneHom.hom ((deligneHom_trivQ_eq a).trans (deligneHom_trivQ_eq ⟨φ⟩).symm)

/-- `ι : H → G` is continuous on real points for the topologies of the coordinates. -/
theorem continuous_app_real {H G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} (ι : H ⟶ G) :
    @Continuous _ _ (.induced (AlgebraicGroup.coordinates H (.of ℚ ℝ)) inferInstance)
      (.induced (AlgebraicGroup.coordinates G (.of ℚ ℝ)) inferInstance) (ι.app (.of ℚ ℝ)).hom := by
  let _ : TopologicalSpace (H.obj (.of ℚ ℝ)) :=
    .induced (AlgebraicGroup.coordinates H (.of ℚ ℝ)) inferInstance
  let _ : TopologicalSpace (G.obj (.of ℚ ℝ)) :=
    .induced (AlgebraicGroup.coordinates G (.of ℚ ℝ)) inferInstance
  refine continuous_induced_rng.2 ?_
  refine continuous_pi (A := fun _ => ℝ) fun f => ?_
  have hc : Continuous (AlgebraicGroup.coordinates H (.of ℚ ℝ)) := continuous_induced_dom
  exact (continuous_apply (A := fun _ => ℝ) (Functor.whiskerRight ι (forget GrpCat) ≫ f)).comp hc

/-- `ι_ℝ ∘ Int(c) = Int(ι(c)) ∘ ι_ℝ`: `ι` is equivariant for conjugation by real points. -/
theorem conjReal_comp_whiskerLeft {H G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} (ι : H ⟶ G)
    (c : H.obj (.of ℚ ℝ)) :
    AlgebraicGroup.conjReal (restrictScalarsReal ⋙ H) c ≫
        Functor.whiskerLeft restrictScalarsReal ι =
      Functor.whiskerLeft restrictScalarsReal ι ≫
        AlgebraicGroup.conjReal (restrictScalarsReal ⋙ G) ((ι.app (.of ℚ ℝ)).hom c) := by
  ext A x
  have e : (ι.app (restrictScalarsReal.obj A)).hom ((H.map (restrictScalarsReal.map
      (CommAlgCat.ofHom (Algebra.ofId ℝ A)))).hom c) = (G.map (restrictScalarsReal.map
      (CommAlgCat.ofHom (Algebra.ofId ℝ A)))).hom ((ι.app (.of ℚ ℝ)).hom c) :=
    congrArg (fun φ => GrpCat.Hom.hom φ c)
      (ι.naturality (restrictScalarsReal.map (CommAlgCat.ofHom (Algebra.ofId ℝ A))))
  simp only [AlgebraicGroup.conjReal, NatTrans.comp_app, Functor.whiskerLeft_app, GrpCat.hom_comp,
    MonoidHom.coe_comp, Function.comp_apply, ConcreteCategory.hom_ofHom,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, Functor.comp_map, map_mul,
    map_inv]
  rw [e]

/-- `1 ∈ G(ℝ)⁺`. -/
theorem one_mem_realIdentityComponent (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) :
    (1 : G.obj (.of ℚ ℝ)) ∈ AlgebraicGroup.realIdentityComponent G :=
  @mem_connectedComponent _ (.induced (AlgebraicGroup.coordinates G (.of ℚ ℝ)) inferInstance) 1

end ShimuraDatum.SpecialSubvarietySanity
