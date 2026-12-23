import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Basic
import Canon.Lemmas.ComplementaryLemmas.Spectral.DiscreteAlgebra
import Mathlib.CategoryTheory.EssentialImage

/-!
# Functions on the torsion of a p-divisible group

The functions on the torsion subgroup schemes of a p-divisible group over an ordinary ring form a
functor on finite abelian `p`-groups with finitely generated projective values. So a p-divisible
group over an ordinary ring `k` is one over the discrete `E∞`-ring `k`.

## Main results

* `ComplementaryLemmas.exists_torsionAlgebras`: the functions on the torsion subgroup schemes.
* `ComplementaryLemmas.exists_isPDivisibleGroup`: every p-divisible group over an ordinary ring is one in
  the sense of ring spectra.
* `ComplementaryLemmas.finite_and_projective_of_isPDivisibleGroup`: over a ring spectrum the path
  components of the functions are finitely generated projective too.
-/

universe u

open CategoryTheory EInfinityRingSpace Opposite

noncomputable section

namespace ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring) {p : ℕ}
  [Fact p.Prime]

/-- Every element of a finite abelian `p`-group is killed by a power of `p`. -/
theorem exists_pow_smul_eq_zero (M : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩)
    (m : M.obj) : ∃ n : ℕ, p ^ n • m = 0 := by
  obtain ⟨hf, hM⟩ := M.property
  have h := Nat.eq_prime_pow_of_unique_prime_dvd (n := Nat.card M.obj) (p := p) Nat.card_pos.ne'
    fun {d} hd hdM => congrArg Subtype.val (Set.mem_singleton_iff.1 (hM ⟨d, hd⟩ hdM))
  exact ⟨_, h ▸ card_nsmul_eq_zero'⟩

/-- Families of objects are determined by the maps out of them. -/
def fullyFaithfulMapsFrom (J : Type*) [Category* J] (C : Type*) [Category.{u} C] :
    (mapsOutOf J C).FullyFaithful where
  preimage {K K'} θ := Quiver.Hom.op
    { app := fun j => (θ.app (K.unop.obj j)).app (op j) (𝟙 _)
      naturality := fun i j g => by
        have h₁ := NatTrans.naturality_apply (θ.app (K.unop.obj j)) g.op (𝟙 (K.unop.obj j))
        have h₂ := congrArg (fun a => a.app (op i) (𝟙 (K.unop.obj i))) (θ.naturality (K.unop.map g))
        refine h₁.symm.trans (Eq.trans ?_ h₂)
        exact congrArg _ ((Category.comp_id _).trans (Category.id_comp _).symm) }
  map_preimage {K K'} θ := by
    ext X j a
    have h := congrArg (fun b => b.app j (𝟙 (K.unop.obj j.unop))) (θ.naturality a)
    exact h.symm.trans (congrArg _ (Category.id_comp _))
  preimage_map {K K'} f := Quiver.Hom.unop_inj (by
    ext j
    exact Category.comp_id _)

instance (J : Type*) [Category* J] (C : Type*) [Category.{u} C] : (mapsOutOf J C).Full :=
  (fullyFaithfulMapsFrom J C).full

instance (J : Type*) [Category* J] (C : Type*) [Category.{u} C] : (mapsOutOf J C).Faithful :=
  (fullyFaithfulMapsFrom J C).faithful

/-- A family of objects is determined by the maps out of them. -/
theorem nonempty_iso_of_mapsOutOf {J : Type*} [Category* J] {C : Type*} [Category.{u} C]
    {K K' : J ⥤ C} (e : (mapsOutOf J C).obj (op K) ≅ (mapsOutOf J C).obj (op K')) (j : J) :
    Nonempty (K.obj j ≅ K'.obj j) :=
  ⟨((fullyFaithfulMapsFrom J C).preimageIso e).unop.symm.app j⟩

/-- The functions on the torsion subgroup schemes of a p-divisible group over an ordinary ring. -/
theorem exists_torsionAlgebras (G : PDivisibleGroupCat R₀ p) :
    ∃ O : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ CommAlgCat.{u} R₀.ring,
      (∀ M, Module.Finite R₀.ring (O.obj M) ∧ Module.Projective R₀.ring (O.obj M)) ∧
        Nonempty (torsionPresheaf p G.obj ≅ (mapsOutOf _ _).obj (op O)) := by
  have hB (M : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩) : ∃ B : CommAlgCat.{u} R₀.ring,
      Module.Finite R₀.ring B ∧ Module.Projective R₀.ring B ∧
        Nonempty ((torsionPresheaf p G.obj).flip.obj (op M) ≅ coyoneda.obj (op B)) := by
    have := M.property.1
    obtain ⟨B, h₁, h₂, ⟨e⟩⟩ := G.property.2.1 M.obj (exists_pow_smul_eq_zero M)
    let e' : (torsionPresheaf p G.obj).flip.obj (op M) ≅ torsion R₀ G.obj M.obj ⋙ forget _ :=
      NatIso.ofComponents (fun A => Equiv.toIso
        { toFun := fun f => AddCommGrpCat.Hom.hom f
          invFun := fun f => AddCommGrpCat.ofHom f
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }) fun _ => rfl
    exact ⟨B, h₁, h₂, ⟨e' ≪≫ e⟩⟩
  let H := (torsionPresheaf p G.obj).flip.rightOp
  let F : CommAlgCat.{u} R₀.ring ⥤ (CommAlgCat.{u} R₀.ring ⥤ Type u)ᵒᵖ := coyoneda.rightOp
  have hH (M) : F.essImage (H.obj M) := by
    obtain ⟨B, -, -, ⟨e⟩⟩ := hB M
    exact ⟨B, ⟨e.op⟩⟩
  let O := Functor.essImage.liftFunctor H F hH
  let e : O ⋙ F ≅ H := Functor.essImage.liftFunctorCompIso H F hH
  refine ⟨O, fun M => ?_, ⟨NatIso.ofComponents (fun A => NatIso.ofComponents
    (fun M => (e.app M.unop).unop.app A) fun {M M'} g => ?_) fun {A A'} f => ?_⟩⟩
  · obtain ⟨B, h₁, h₂, ⟨e'⟩⟩ := hB M
    let i : O.obj M ≅ B := F.preimageIso (e.app M ≪≫ e'.op.symm)
    have := (CommAlgCat.algEquivOfIso i).symm
    exact ⟨.equiv this.toLinearEquiv, .of_equiv this.toLinearEquiv⟩
  · exact (congrArg (fun h => h.unop.app A) (e.hom.naturality g.unop)).symm
  · ext M : 2
    exact (e.app M.unop).unop.hom.naturality f

/-- Every p-divisible group over an ordinary ring `k` is one over the discrete `E∞`-ring `k`. -/
theorem exists_isPDivisibleGroup (k : Type u) [CommRing k]
    (G : PDivisibleGroupCat (discretePi0 P k) p) :
    ∃ F : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under (ofCommRing P k),
      IsPDivisibleGroup (discretePi0 P k) p F ∧
        Nonempty (torsionPresheaf p G.obj ≅ (familyPoints (discretePi0 P k) p).obj (op F)) := by
  obtain ⟨O, hO, ⟨e⟩⟩ := exists_torsionAlgebras (discretePi0 P k) G
  have e' : torsionPresheaf p G.obj ≅
      (familyPoints (discretePi0 P k) p).obj (op (O ⋙ discreteAlgebra P k)) :=
    e ≪≫ (mapsOutOf _ _).mapIso
      (Functor.isoWhiskerLeft O (discreteAlgebraPathComponents P k)).symm.op
  refine ⟨O ⋙ discreteAlgebra P k, ⟨fun M => ?_, G, ⟨e'⟩⟩, ⟨e'⟩⟩
  have : Module.Projective k (O.obj M) := (hO M).2
  exact isFlat_discreteAlgebra P k (O.obj M)

/-- The functions on the torsion subgroup schemes of a p-divisible group over a ring spectrum are
finitely generated projective on path components. -/
theorem finite_and_projective_of_isPDivisibleGroup
    {F : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under R}
    (hF : IsPDivisibleGroup R₀ p F) (M : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩) :
    Module.Finite R₀.ring ((pathComponentsFunctor R₀).obj (F.obj M)) ∧
      Module.Projective R₀.ring ((pathComponentsFunctor R₀).obj (F.obj M)) := by
  obtain ⟨G, ⟨e⟩⟩ := hF.exists_iso
  obtain ⟨O, hO, ⟨e'⟩⟩ := exists_torsionAlgebras R₀ G
  obtain ⟨i⟩ := nonempty_iso_of_mapsOutOf (e'.symm ≪≫ e) M
  have := (hO M).1
  have := (hO M).2
  exact ⟨.equiv (CommAlgCat.algEquivOfIso i).toLinearEquiv,
    .of_equiv (CommAlgCat.algEquivOfIso i).toLinearEquiv⟩

end ComplementaryLemmas
