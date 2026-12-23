import Canon.Lemmas.EtaleDuality.Engine.AffineSite
import Canon.Lemmas.EtaleDuality.Engine.HomModule
import Canon.Lemmas.EtaleDuality.Engine.Retraction
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.Functors
import Canon.Lemmas.StatementNotions.EtaleCohomology.FamilyRetraction
import Canon.Lemmas.StatementNotions.EtaleCohomology.TorsionComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.KernelSheaf

/-!
# Étale sheaves from flasque complexes

Let `Z` be a scheme over a ring `k`, and `J` a flasque complex of functors on `k`-algebras. Its
values on the affine étale schemes over `Z` are sheaves with natural retractions for covers. We take
the additive maps from a finite ring `κ` of prime characteristic `ℓ` to them, so that only the
elements that `ℓ` kills matter.

## Main definitions

* `EtaleDuality.functions`: the functions on the affine étale schemes over `Z`.
* `EtaleDuality.flasqueSheaf`: the sheaves of the additive maps from `κ` to the values of `J`.

## Main results

* `EtaleDuality.hasRetractions_flasqueSheaf`: these sheaves have natural retractions.
* `EtaleDuality.exact_flasqueDifferential`: they form an exact sequence if the torsion complex has
  no cohomology on strict localisations.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TensorProduct
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace EtaleDuality

open AffineEtale

variable {k : Type u} [CommRing k] {Z : Scheme.{u}} (π : Z ⟶ Spec (.of k))

/-- The functions on an affine étale scheme over a scheme over `k` are a `k`-algebra. -/
@[reducible] def functionAlgebra (U : Z.AffineEtale) : Algebra k (ring U) :=
  (Spec.preimage (U.hom ≫ π)).hom.toAlgebra

lemma preimage_comp_ringMap {U V : Z.AffineEtale} (f : U ⟶ V) :
    Spec.preimage (V.hom ≫ π) ≫ ringMap f = Spec.preimage (U.hom ≫ π) :=
  Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← specMap_ringMap f, Category.assoc])

/-- The restriction of functions. -/
def functionMap {U V : Z.AffineEtale} (f : U ⟶ V) :
    letI := functionAlgebra π U
    letI := functionAlgebra π V
    ring V →ₐ[k] ring U :=
  letI := functionAlgebra π U
  letI := functionAlgebra π V
  { (ringMap f).hom with commutes' r := congr($(preimage_comp_ringMap π f) r) }

/-- The functions on an affine étale scheme over a scheme over `k`, as a functor. -/
def functions : Z.AffineEtaleᵒᵖ ⥤ CommAlgCat.{u} k where
  obj U := letI := functionAlgebra π U.unop; .of k (ring U.unop)
  map {U V} f := letI := functionAlgebra π U.unop
    letI := functionAlgebra π V.unop
    CommAlgCat.ofHom (functionMap π f.unop)

section Sheaf

variable (κ : Type u) [CommRing κ] (J : FlasqueComplex.{u, u} k) (n : ℕ)

/-- The additive maps from `κ` to the values of a flasque complex. -/
def flasquePresheaf : Z.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} κ := functions π ⋙ J.X n ⋙ homFunctor κ

attribute [local instance] overAlgebra in
/-- The values of a flasque complex have natural retractions for finite covers. -/
theorem nonempty_retraction_flasquePresheaf {U : Z.AffineEtale} {ι : Type u} [Finite ι]
    (V : ι → Over U)
    (hV : ∀ p, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (algebraMap (ring U) (ring (V i).left)))) :
    Nonempty ((etaleCover V).Retraction (flasquePresheaf π κ J n)) := by
  let (E : Z.AffineEtale) := functionAlgebra π E
  have (E : Over U) : IsScalarTower k (ring U) (ring E.left) :=
    .of_algebraMap_eq' congr($(preimage_comp_ringMap π E.hom).hom).symm
  obtain ⟨ρ, h₁, h₂⟩ := J.exists_retraction_family n (ring U) (fun i ↦ ring (V i).left) hV
  let α (E : Over U) (i : ι) :
      ring (baseChangeObj (V i) E) →ₐ[k] ring E.left ⊗[ring U] ring (V i).left :=
    { RingHom.id _ with
      commutes' r := congr($(preimage_comp_ringMap π (baseChangeFst (V i) E)) r).symm }
  let r (E : Over U) : (∀ i, HomModule κ (J.obj n (ring (baseChangeObj (V i) E)))) →ₗ[κ]
      HomModule κ (J.obj n (ring E.left)) :=
    { toFun x := (ρ (ring E.left)).comp (AddMonoidHom.mk' (fun a i ↦ J.map n (α E i) (x i a))
        fun a b ↦ funext fun i ↦ by rw [map_add, map_add]; rfl)
      map_add' x y := HomModule.ext fun a ↦ (congrArg (ρ _) (funext fun i ↦
        map_add (J.map n (α E i)) (x i a) (y i a))).trans (map_add (ρ _) _ _)
      map_smul' _ _ := rfl }
  have h₃ {E E' : Over U} (f : E ⟶ E')
      (x : ∀ i, HomModule κ (J.obj n (ring (baseChangeObj (V i) E')))) (a : κ) :
      r E (fun i ↦ HomModule.map κ (J.map n (functionMap π ((baseChange (V i)).map f))) (x i)) a =
        J.map n (functionMap π f.left) (r E' x a) := by
    refine Eq.trans (congrArg (ρ _) (funext fun i ↦ ?_))
      (h₂ _ _ (algHom f) fun i ↦ J.map n (α E' i) (x i a)).symm
    exact (J.map_comp n (α E i) (functionMap π ((baseChange (V i)).map f)) (x i a)).symm.trans
      (J.map_comp n ((Algebra.TensorProduct.map (algHom f)
        (AlgHom.id (ring U) (ring (V i).left))).restrictScalars k) (α E' i) (x i a))
  have h₄ (E : Over U) (x : HomModule κ (J.obj n (ring E.left))) (a : κ) :
      r E (fun i ↦ HomModule.map κ (J.map n (functionMap π (baseChangeFst (V i) E))) x) a = x a :=
    (congrArg (ρ _) (funext fun i ↦ (J.map_comp n (α E i)
      (functionMap π (baseChangeFst (V i) E)) (x a)).symm)).trans (h₁ _ _)
  exact ⟨{
    toLinearMap := r
    map f x := HomModule.ext (h₃ f x)
    restrict E x := HomModule.ext (h₄ E x) }⟩

/-- The sheaf of the additive maps from `κ` to the values of a flasque complex. -/
def flasqueSheaf : Sheaf (Scheme.AffineEtale.topology Z) (ModuleCat.{u} κ) :=
  ⟨flasquePresheaf π κ J n, isSheaf_of_retractions (𝒯 := etaleCovers)
    (fun _ _ ↦ exists_etaleCovers_mem) fun _ _ ⟨_, _, V, hV, h⟩ ↦
      h ▸ nonempty_retraction_flasquePresheaf π κ J n V hV⟩

/-- The sheaves of a flasque complex have natural retractions for finite covers. -/
theorem hasRetractions_flasqueSheaf : HasRetractions etaleCovers (flasqueSheaf π κ J n).obj :=
  fun _ _ ⟨_, _, V, hV, h⟩ ↦ h ▸ nonempty_retraction_flasquePresheaf π κ J n V hV

/-- The differential of the sheaves of a flasque complex. -/
def flasqueDifferential : flasqueSheaf π κ J n ⟶ flasqueSheaf π κ J (n + 1) :=
  ⟨Functor.whiskerRight (Functor.whiskerLeft (functions π) (J.differential n)) (homFunctor κ)⟩

theorem flasqueDifferential_comp :
    flasqueDifferential π κ J n ≫ flasqueDifferential π κ J (n + 1) = 0 := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
    HomModule.ext fun a ↦ ?_)))
  let := functionAlgebra π U.unop
  exact J.d_d n _

end Sheaf

section Exact

variable (J : FlasqueComplex.{u, u} k) {n ℓ : ℕ}

/-- Values of a flasque complex that are differentials on the strict localisations are locally
differentials. -/
theorem exists_mem_topology_of_isTorsionBoundary {U : Z.AffineEtale}
    {x : (J.X (n + 1)).obj ((functions π).obj (op U))} (hx : ℓ • x = 0)
    (h : letI := functionAlgebra π U
      ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra (ring U) B] [IsScalarTower k (ring U) B],
        IsStrictLocalization (ring U) B →
          J.IsTorsionBoundary ℓ (n + 1) (J.map (n + 1) (IsScalarTower.toAlgHom k (ring U) B) x)) :
    ∃ S ∈ Scheme.AffineEtale.topology Z U, ∀ ⦃V : Z.AffineEtale⦄ (f : V ⟶ U), S f →
      ∃ y, ℓ • y = 0 ∧
        (J.differential n).app _ y = (J.X (n + 1)).map ((functions π).map f.op) x := by
  let := functionAlgebra π U
  have hJ (n : ℕ) := ((J.isFlasque n).torsion ℓ).preservesFilteredColimits
  let S : Sieve U :=
    { arrows V f := ∃ y, ℓ • y = 0 ∧
        (J.differential n).app _ y = (J.X (n + 1)).map ((functions π).map f.op) x
      downward_closed := by
        rintro V W f ⟨y, hy, hyx⟩ g
        refine ⟨(J.X n).map ((functions π).map g.op) y, by rw [← map_nsmul, hy, map_zero], ?_⟩
        rw [NatTrans.naturality_apply, hyx, op_comp, Functor.map_comp, Functor.map_comp]
        rfl }
  refine ⟨S, mem_topology_iff.2 fun p ↦ ?_, fun V f hf ↦ hf⟩
  obtain ⟨B, _, _, hB, hp⟩ := exists_isStrictLocalization p.asIdeal
  let : Algebra k B := ((algebraMap (ring U) B).comp (algebraMap k (ring U))).toAlgebra
  have : IsScalarTower k (ring U) B := .of_algebraMap_eq' rfl
  let x' : (torsionFunctor (J.X (n + 1)) ℓ).obj (.of k (ring U)) := ⟨x, hx⟩
  obtain ⟨y, hy, hyx⟩ := h B hB
  obtain ⟨T, _, _, _, _, _, hpT, y, hyx⟩ := hB.exists_etale_app_eq (J.torsionD ℓ n) hp (x := x')
    ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  refine ⟨ofEtale U T, ofEtaleMap U T, ?_, hpT⟩
  let := functionAlgebra π (ofEtale U T)
  let β : T →ₐ[k] ring (ofEtale U T) :=
    { RingHom.id T with
      commutes' r := (IsScalarTower.algebraMap_apply k (ring U) T r).trans
        congr($(preimage_comp_ringMap π (ofEtaleMap U T)) r) }
  let y' : J.obj n T := y.1
  refine ⟨J.map n β y',
    (map_nsmul (J.map n β) ℓ y').symm.trans ((congrArg _ y.2).trans (map_zero _)), ?_⟩
  refine (J.d_map n β y').trans ((congrArg (J.map (n + 1) β) (congrArg Subtype.val hyx)).trans ?_)
  exact (J.map_comp (n + 1) β (IsScalarTower.toAlgHom k (ring U) T) x).symm

/-- The sheaves of a flasque complex form an exact sequence in the degrees where the torsion complex
has no cohomology on strict localisations. -/
theorem exact_flasqueDifferential (κ : Type u) [CommRing κ] [Finite κ] [Fact ℓ.Prime]
    [Algebra (ZMod ℓ) κ]
    (h : ∀ (U : Z.AffineEtale), letI := functionAlgebra π U
      ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra (ring U) B] [IsScalarTower k (ring U) B],
        IsStrictLocalization (ring U) B → ∀ x : J.obj (n + 1) B, ℓ • x = 0 → J.d (n + 1) B x = 0 →
          J.IsTorsionBoundary ℓ (n + 1) x) :
    (ShortComplex.mk _ _ (flasqueDifferential_comp π κ J n)).Exact :=
  exact_of_locally _ fun U x hx ↦ by
    let := functionAlgebra π U
    let x' : HomModule κ ((J.X (n + 1)).obj ((functions π).obj (op U))) := x
    refine ⟨_, imageSieve_homFunctor_mem (Functor.whiskerLeft (functions π) (J.differential n)) x'
      fun a ↦ exists_mem_topology_of_isTorsionBoundary π J (x'.nsmul_apply ℓ a) fun B _ _ _ _ hB ↦
        ?_, fun V f hf ↦ hf⟩
    let a' : J.obj (n + 1) (ring U) := x' a
    have ha : J.d (n + 1) (ring U) a' = 0 :=
      congrArg (fun z : HomModule κ ((J.X (n + 2)).obj ((functions π).obj (op U))) ↦ z a) hx
    refine h U B hB _ ?_ ?_
    · exact (map_nsmul (J.map (n + 1) _) ℓ a').symm.trans
        ((congrArg _ (x'.nsmul_apply ℓ a)).trans (map_zero _))
    · exact (J.d_map (n + 1) _ a').trans ((congrArg _ ha).trans (map_zero _))

end Exact

end EtaleDuality
