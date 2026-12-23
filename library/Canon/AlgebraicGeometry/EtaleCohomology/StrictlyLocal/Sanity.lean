import Canon.AlgebraicGeometry.EtaleCohomology.StrictlyLocal
import Canon.AlgebraicGeometry.Perverse.Purity
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Henselian

universe u v u' v'

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- Every étale neighbourhood `(U, ū)` of `x̄` maps `Γ(U, O_U)` to `O_{X,x̄}`, compatibly with
the morphisms of neighbourhoods.
Catalogue: nt-con-strictly-local-ring-2. -/
theorem GeometricPoint.exists_strictlyLocalRing_cocone (x : X.GeometricPoint) :
    ∃ φ : ∀ (U : X.Etale), (pointSmallEtale x.hom).fiber.obj U →
        (Γ(U.left, ⊤) ⟶ x.strictlyLocalRing),
      ∀ (U V : X.Etale) (f : U ⟶ V) (u : (pointSmallEtale x.hom).fiber.obj U),
        f.left.appTop ≫ φ U u = φ V ((pointSmallEtale x.hom).fiber.map f u) :=
  ⟨fun U u => (pointSmallEtale x.hom).toPresheafFiber U u
      ((Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ),
    fun _ _ f u => (pointSmallEtale x.hom).toPresheafFiber_w f u
      ((Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ)⟩

/-- If the geometric point `x̄ : Spec Ω → X` is itself étale, then `(Spec Ω, x̄)` is the initial
étale neighbourhood and `O_{X,x̄} ≅ Γ(Spec Ω) = Ω`.
Catalogue: nt-con-strictly-local-ring-2. -/
theorem GeometricPoint.nonempty_strictlyLocalRing_iso_of_etale (x : X.GeometricPoint)
    [hx : Etale x.hom] : Nonempty (x.strictlyLocalRing ≅ Γ(Spec (.of x.field), ⊤)) := by
  let h : (pointSmallEtale x.hom).fiber.CorepresentableBy (Etale.mk x.hom) :=
    { homEquiv := (Etale.forgetFullyFaithful X).homEquiv
      homEquiv_comp := fun g f => (Etale.forget X).map_comp f g }
  let G := (CategoryOfElements.π (pointSmallEtale x.hom).fiber).op ⋙
    ((Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ)
  exact ⟨(colimit.isColimit G).coconePointUniqueUpToIso
    (colimitOfDiagramTerminal (Functor.Elements.isInitialOfCorepresentableBy h).op G)⟩

/-- The strictly local ring of `Spec Ω` (`Ω` separably closed) at its identity geometric
point is `Ω`.
Catalogue: nt-con-strictly-local-ring-2. -/
theorem GeometricPoint.nonempty_strictlyLocalRing_spec_iso (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] :
    Nonempty ((({ field := Ω, hom := 𝟙 (Spec (.of Ω)) } : (Spec (.of Ω)).GeometricPoint)
      ).strictlyLocalRing ≅ CommRingCat.of Ω) :=
  ⟨(GeometricPoint.nonempty_strictlyLocalRing_iso_of_etale
      ({ field := Ω, hom := 𝟙 (Spec (.of Ω)) } : (Spec (.of Ω)).GeometricPoint)
      (hx := inferInstanceAs (Etale (𝟙 (Spec (.of Ω)))))).some ≪≫ Scheme.ΓSpecIso _⟩

/-- Every étale neighbourhood `(U, u)` of a point `x` with separably closed residue field maps
`Γ(U, O_U)` to `O_{X,x̄}` over the map from `Γ(X, O_X)`.
Catalogue: nt-con-strictly-local-ring. -/
theorem exists_strictlyLocalRing_etaleNeighborhood (x : X) [IsSepClosed (X.residueField x)] :
    ∃ φ₀ : Γ(X, ⊤) ⟶ X.strictlyLocalRing x, ∀ e : X.EtaleNeighborhood x,
      ∃ ψ : Γ(e.U.left, ⊤) ⟶ X.strictlyLocalRing x, e.U.hom.appTop ≫ ψ = φ₀ := by
  let y : X.GeometricPoint := { field := X.residueField x, hom := X.fromSpecResidueField x }
  obtain ⟨φ, hφ⟩ := GeometricPoint.exists_strictlyLocalRing_cocone y
  refine ⟨φ (Etale.mk (𝟙 X))
    (Over.homMk (U := Over.mk y.hom) (V := Over.mk (𝟙 X)) y.hom (Category.comp_id _)), fun e => ?_⟩
  obtain ⟨l, hl, -⟩ := exists_fac_of_etale_of_isSepClosed (Ω := y.field) e.U.hom y.hom e.pt
    (e.hom_pt.trans (fromSpecResidueField_apply x default).symm)
  refine ⟨φ e.U (Over.homMk (U := Over.mk y.hom) (V := (Etale.forget X).obj e.U) l hl), ?_⟩
  refine (hφ e.U (Etale.mk (𝟙 X))
    (MorphismProperty.Over.homMk e.U.hom (Category.comp_id _)) _).trans ?_
  exact congrArg (φ _) ((Over.mkIdTerminal (X := X)).hom_ext _ _)

/-- At a point `x` for which `Spec κ(x) → X` is étale (an isolated reduced point, e.g. a point of
`Spec Ω`), the étale local ring is the residue field: `O_{X,x̄} ≅ κ(x)`.
Catalogue: nt-con-strictly-local-ring. -/
theorem nonempty_strictlyLocalRing_iso_residueField (x : X) [IsSepClosed (X.residueField x)]
    [Etale (X.fromSpecResidueField x)] :
    Nonempty (X.strictlyLocalRing x ≅ X.residueField x) :=
  ⟨(GeometricPoint.nonempty_strictlyLocalRing_iso_of_etale
      ({ field := X.residueField x, hom := X.fromSpecResidueField x } : X.GeometricPoint)
      (hx := inferInstanceAs (Etale (X.fromSpecResidueField x)))).some ≪≫ Scheme.ΓSpecIso _⟩

/-- The local ring along the closure of a point `x` is the local ring `O_{X,x}`.
Catalogue: nt-con-local-ring-at-the-generic-point-of-a-subvariety. -/
theorem localRingAlong_closure_singleton (x : X) :
    X.localRingAlong ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩ =
      X.presheaf.stalk x :=
  congrArg (X.presheaf.stalk ·) ((irreducibleSetEquivPoints (α := X)).apply_symm_apply x)

/-- For `X` irreducible, the local ring along `Z = X` is the function field of `X`.
Catalogue: nt-con-local-ring-at-the-generic-point-of-a-subvariety. -/
theorem localRingAlong_univ [IrreducibleSpace X] :
    X.localRingAlong ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩ =
      X.functionField :=
  rfl

variable {A : Type u'} [Category.{v'} A] [HasProducts.{u} A]

/-- `Λ_x(U)` is zero (terminal) when no point of `U` lies over `x`.
Catalogue: nt-con-skyscraper-sheaf-tale-site-of-a-variety. -/
theorem nonempty_isTerminal_etaleSkyscraperSheaf (x : X) [IsSepClosed (X.residueField x)]
    (Λ : A) (U : X.Etale) (hU : ∀ u : U.left, U.hom u ≠ x) :
    Nonempty (IsTerminal ((X.etaleSkyscraperSheaf x Λ).obj.obj (op U))) := by
  have hE : IsEmpty ((pointSmallEtale (Ω := X.residueField x)
      (X.fromSpecResidueField x)).fiber.obj U) :=
    ⟨fun t => hU _ (pointSmallEtaleFiberObjToPreimage (Ω := X.residueField x)
      (X.fromSpecResidueField x) (fromSpecResidueField_apply x default) t).2⟩
  exact ⟨IsTerminal.ofUniqueHom (fun _ => Pi.lift fun b => (hE.false b).elim)
    (fun _ _ => Pi.hom_ext _ _ fun b => (hE.false b).elim)⟩

/-- The global sections of `Λ_x` are `Λ`: `Λ_x(X) ≅ Λ`.
Catalogue: nt-con-skyscraper-sheaf-tale-site-of-a-variety. -/
theorem nonempty_etaleSkyscraperSheaf_obj_iso (x : X) [IsSepClosed (X.residueField x)]
    (Λ : A) : Nonempty ((X.etaleSkyscraperSheaf x Λ).obj.obj (op (Etale.mk (𝟙 X))) ≅ Λ) := by
  let _ : Unique ((pointSmallEtale (Ω := X.residueField x)
      (X.fromSpecResidueField x)).fiber.obj (Etale.mk (𝟙 X))) :=
    ⟨⟨(Over.mkIdTerminal (X := X)).from _⟩, fun _ => (Over.mkIdTerminal (X := X)).hom_ext _ _⟩
  exact ⟨productUniqueIso (fun _ : (pointSmallEtale (Ω := X.residueField x)
    (X.fromSpecResidueField x)).fiber.obj (Etale.mk (𝟙 X)) => Λ)⟩

section AffineLine

/-- On an integral scheme, a nonzero global section stays nonzero in `O_{X,x̄}`. An element
of the filtered colimit vanishes iff it vanishes on some étale neighbourhood `(U, ū)`, and
`Γ(X) → Γ(U)` is injective there because `O_{X,u} → O_{U,u}` is flat and local. -/
private theorem toPresheafFiber_ne_zero_of_isIntegral [IsIntegral X] (x : X.GeometricPoint)
    (u₀ : (pointSmallEtale x.hom).fiber.obj (Etale.mk (𝟙 X))) (s : Γ(X, ⊤)) (hs : s ≠ 0) :
    (pointSmallEtale x.hom).toPresheafFiber (Etale.mk (𝟙 X)) u₀
      ((Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ) s ≠ 0 := by
  have key : ∀ {Z : Scheme.{u}} (g : Z ⟶ X) [Flat g] (z : Z), g.appTop s ≠ 0 := by
    intro Z g _ z hg
    algebraize [(g.stalkMap z).hom]
    have : Module.FaithfullyFlat (X.presheaf.stalk (g z)) (Z.presheaf.stalk z) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap g z) (g.toLRSHom.prop z)
    apply hs
    apply germ_injective_of_isIntegral X (g z) (U := ⊤) trivial
    rw [map_zero]
    apply ‹RingHom.FaithfullyFlat _›.injective
    rw [map_zero]
    refine (g.germ_stalkMap_apply ⊤ z trivial s).trans ?_
    erw [hg, map_zero]
  intro h
  obtain ⟨Y, f, y, -, hf⟩ := ((pointSmallEtale x.hom).toPresheafFiber_eq_iff' (P :=
    (Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ) _ u₀ s 0).1 (by rw [h, map_zero])
  simp only [Functor.comp_map, Functor.op_map, Γ_map_op, map_zero] at hf
  have : Flat f.left := inferInstance
  exact @key _ f.left this (y.left (default : Spec (.of x.field))) hf

/-- If `2 ≠ 0` in `Ω`, then `1 + T` is a square in `O_{X,x̄}` for every geometric point `x̄`
of `X = Spec Ω[T]` lying over the origin. Witness: the standard étale neighbourhood
`Ω[T][S, S⁻¹]/(S² − 1 − T)` (that is, `T ↦ S² − 1` on `Spec Ω[S, S⁻¹]`) at the point `S = 1`. -/
private theorem exists_mul_self_eq_one_add_X_aux (Ω : Type u) [Field Ω] (h2 : (2 : Ω) ≠ 0)
    (x : (Spec (.of (Polynomial Ω))).GeometricPoint)
    (hx : x.hom default = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Ω))) default)
    (u₀ : (pointSmallEtale x.hom).fiber.obj (Etale.mk (𝟙 _))) :
    ∃ y : ToType ((pointSmallEtale x.hom).presheafFiber.obj
        ((Etale.forget _ ⋙ Over.forget _).op ⋙ Scheme.Γ)),
      y * y = (pointSmallEtale x.hom).toPresheafFiber (Etale.mk (𝟙 _)) u₀
        ((Etale.forget _ ⋙ Over.forget _).op ⋙ Scheme.Γ)
        ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv (1 + Polynomial.X)) := by
  obtain ⟨P, hf, hg⟩ : ∃ P : StandardEtalePair (Polynomial Ω),
      P.f = Polynomial.X ^ 2 - Polynomial.C (1 + Polynomial.X) ∧ P.g = Polynomial.X :=
    ⟨⟨_, Polynomial.monic_X_pow_sub_C _ two_ne_zero, Polynomial.X,
      Polynomial.C (Polynomial.C 2⁻¹), 0, 1, by
      simp only [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero,
        mul_zero, add_zero, pow_one]
      rw [mul_right_comm, ← Polynomial.C_mul,
        show ((2 : ℕ) : Polynomial Ω) * Polynomial.C 2⁻¹ = 1 by
          rw [Nat.cast_ofNat, ← map_ofNat Polynomial.C 2, ← Polynomial.C_mul, mul_inv_cancel₀ h2,
            Polynomial.C_1], Polynomial.C_1, one_mul, Nat.add_one_sub_one, pow_one]⟩, rfl, rfl⟩
  let φ : CommRingCat.of (Polynomial Ω) ⟶ CommRingCat.of P.Ring :=
    CommRingCat.ofHom (algebraMap _ _)
  have : Etale (Spec.map φ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 inferInstance
  let _ : Algebra (Polynomial Ω) Ω := (Polynomial.evalRingHom 0).toAlgebra
  have hmap : P.HasMap (1 : Ω) :=
    ⟨by simp [hf, RingHom.algebraMap_toAlgebra], by simp [hg]⟩
  let ū₀ := Spec.map (CommRingCat.ofHom (P.lift 1 hmap).toRingHom)
  have hπ : (Spec.map φ) (ū₀ default) = x.hom default := by
    have e : φ ≫ CommRingCat.ofHom (P.lift 1 hmap).toRingHom =
        CommRingCat.ofHom (Polynomial.evalRingHom 0) :=
      CommRingCat.hom_ext (RingHom.ext fun p => (P.lift 1 hmap).commutes p)
    rw [hx, ← Scheme.Hom.comp_apply, ← Spec.map_comp, e]
  obtain ⟨l, hl, -⟩ := exists_fac_of_etale_of_isSepClosed (Spec.map φ) x.hom (ū₀ default) hπ
  let U : (Spec (.of (Polynomial Ω))).Etale := Etale.mk (Spec.map φ)
  let u : (pointSmallEtale x.hom).fiber.obj U := Over.homMk l hl
  let f : U ⟶ Etale.mk (𝟙 _) := MorphismProperty.Over.homMk (Spec.map φ) (Category.comp_id _)
  let F := (Etale.forget (Spec (.of (Polynomial Ω))) ⋙ Over.forget _).op ⋙ Scheme.Γ
  let t : ToType (F.obj (op U)) := (ΓSpecIso (.of P.Ring)).inv P.X
  refine ⟨(pointSmallEtale x.hom).toPresheafFiber U u F t, ?_⟩
  refine (map_mul (ConcreteCategory.hom ((pointSmallEtale x.hom).toPresheafFiber U u F)) t t
    ).symm.trans ?_
  rw [show u₀ = (pointSmallEtale x.hom).fiber.map f u from
    (Over.mkIdTerminal (X := Spec (.of (Polynomial Ω)))).hom_ext _ _]
  refine Eq.trans ?_ ((pointSmallEtale x.hom).toPresheafFiber_w_apply f u F
    ((ΓSpecIso (.of (Polynomial Ω))).inv (1 + Polynomial.X) : ToType (F.obj (op (Etale.mk (𝟙 _))))))
  congr 1
  have hX : P.X * P.X = algebraMap (Polynomial Ω) P.Ring (1 + Polynomial.X) := by
    have := (StandardEtalePair.hasMap_X (P := P)).1
    rw [hf] at this
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at this
    rw [← sub_eq_zero, ← pow_two, this]
  change (ΓSpecIso _).inv P.X * (ΓSpecIso _).inv P.X =
    (Spec.map φ).appTop ((ΓSpecIso _).inv (1 + Polynomial.X))
  rw [← map_mul, hX, ← CommRingCat.comp_apply, ← ΓSpecIso_inv_naturality]
  rfl

/-- A ring isomorphic to a separably closed field is separably closed. -/
private theorem isSepClosed_of_ringEquiv {K L : Type*} [Field K] [Field L] [IsSepClosed K]
    (e : K ≃+* L) : IsSepClosed L := by
  refine IsSepClosed.of_exists_root _ fun p _ hirr hsep => ?_
  obtain ⟨r, hr⟩ := IsSepClosed.exists_root (p.map e.symm.toRingHom)
    (by rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne')
    hsep.map
  have hp : p = (p.map e.symm.toRingHom).map e.toRingHom := by
    rw [Polynomial.map_map, ← RingEquiv.toRingHom_trans, RingEquiv.symm_trans_self,
      RingEquiv.toRingHom_refl, Polynomial.map_id]
  refine ⟨e.toRingHom r, ?_⟩
  rw [hp, Polynomial.eval_map, Polynomial.eval₂_at_apply, hr.eq_zero, map_zero]

/-- The residue field of `Spec Ω[T]` at the point `(T)` is `Ω`, so it is separably closed
when `Ω` is. -/
private theorem isSepClosed_residueField_of_asIdeal (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (x₀ : Spec (.of (Polynomial Ω)))
    (hI : x₀.asIdeal = RingHom.ker (Polynomial.evalRingHom (0 : Ω))) :
    IsSepClosed ((Spec (.of (Polynomial Ω))).residueField x₀) := by
  have : x₀.asIdeal.IsMaximal :=
    hI ▸ RingHom.ker_isMaximal_of_surjective _ fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩
  let g : Ω →+* x₀.asIdeal.ResidueField := (algebraMap (Polynomial Ω) _).comp Polynomial.C
  have hg : Function.Bijective g := ⟨g.injective, fun z => by
    obtain ⟨p, rfl⟩ := x₀.asIdeal.algebraMap_residueField_surjective z
    refine ⟨p.eval 0, ?_⟩
    rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero, hI,
      RingHom.mem_ker, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C, sub_self]⟩
  exact isSepClosed_of_ringEquiv ((RingEquiv.ofBijective g hg).trans
    (Spec.residueFieldIso _ x₀).commRingCatIsoToRingEquiv.symm)

/-- The residue field of `Spec Ω[T]` at the origin `T = 0` is separably closed. -/
private instance isSepClosed_residueField_origin (Ω : Type u) [Field Ω] [IsSepClosed Ω] :
    IsSepClosed ((Spec (.of (Polynomial Ω))).residueField
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Ω))) default)) := by
  refine isSepClosed_residueField_of_asIdeal Ω _ ?_
  rw [Spec.map_apply]
  generalize (default : Spec (.of Ω)) = y
  have h0 : (y : PrimeSpectrum Ω).asIdeal = ⊥ :=
    @Ideal.eq_bot_of_prime _ _ _ (PrimeSpectrum.isPrime (y : PrimeSpectrum Ω))
  ext p
  change Polynomial.evalRingHom 0 p ∈ (y : PrimeSpectrum Ω).asIdeal ↔ _
  rw [h0, Ideal.mem_bot, RingHom.mem_ker]

/-- Positive dimension: for `X = 𝔸¹_Ω = Spec Ω[T]` and `x̄` the origin `T = 0`, the image of `T` in
`O_{X,x̄}` is nonzero (so `O_{X,x̄}` is not the residue field `Ω`).
Catalogue: nt-con-strictly-local-ring-2. -/
theorem GeometricPoint.affineLine_origin_X_ne_zero (Ω : Type u) [Field Ω] [IsSepClosed Ω] :
    let x : (Spec (.of (Polynomial Ω))).GeometricPoint :=
      { field := Ω, hom := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) }
    ((pointSmallEtale x.hom).toPresheafFiber (Etale.mk (𝟙 _))
        (Over.homMk (U := Over.mk x.hom) (V := Over.mk (𝟙 _)) x.hom (Category.comp_id _))
        ((Etale.forget _ ⋙ Over.forget _).op ⋙ Scheme.Γ) : Γ(_, ⊤) ⟶ x.strictlyLocalRing)
      ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv Polynomial.X) ≠ 0 :=
  toPresheafFiber_ne_zero_of_isIntegral _ _ _
    ((map_ne_zero_iff _ (ΓSpecIso _).commRingCatIsoToRingEquiv.symm.injective).2
      Polynomial.X_ne_zero)

/-- Positive dimension: for `X = 𝔸¹_Ω` and `x̄` the origin, if `2 ≠ 0` in `Ω` then `1 + T` is a
square in `O_{X,x̄}`; it is not a square in the Zariski local ring `Ω[T]_(T)`.
Catalogue: nt-con-strictly-local-ring-2. -/
theorem GeometricPoint.affineLine_origin_exists_mul_self_eq_one_add_X (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) :
    let x : (Spec (.of (Polynomial Ω))).GeometricPoint :=
      { field := Ω, hom := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) }
    ∃ y : x.strictlyLocalRing, y * y =
      ((pointSmallEtale x.hom).toPresheafFiber (Etale.mk (𝟙 _))
        (Over.homMk (U := Over.mk x.hom) (V := Over.mk (𝟙 _)) x.hom (Category.comp_id _))
        ((Etale.forget _ ⋙ Over.forget _).op ⋙ Scheme.Γ) : Γ(_, ⊤) ⟶ x.strictlyLocalRing)
      ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv (1 + Polynomial.X)) :=
  exists_mul_self_eq_one_add_X_aux Ω h2 _ rfl _

/-- Positive dimension: at the origin `x` of `X = 𝔸¹_Ω = Spec Ω[T]` (`κ(x) = Ω`), the image of `T`
in the étale local ring `O_{X,x̄}` is nonzero (so it is not the residue field `κ(x)`).
Catalogue: nt-con-strictly-local-ring. -/
theorem strictlyLocalRing_affineLine_origin_X_ne_zero (Ω : Type u) [Field Ω] [IsSepClosed Ω] :
    let y : (Spec (.of (Polynomial Ω))).GeometricPoint :=
      { field := (Spec (.of (Polynomial Ω))).residueField
          (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Ω))) default)
        hom := (Spec _).fromSpecResidueField _ }
    ((pointSmallEtale y.hom).toPresheafFiber (Etale.mk (𝟙 _))
        (Over.homMk (U := Over.mk y.hom) (V := Over.mk (𝟙 _)) y.hom (Category.comp_id _))
        ((Etale.forget _ ⋙ Over.forget _).op ⋙ Scheme.Γ) :
        Γ(_, ⊤) ⟶ (Spec (.of (Polynomial Ω))).strictlyLocalRing
          (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Ω))) default))
      ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv Polynomial.X) ≠ 0 :=
  toPresheafFiber_ne_zero_of_isIntegral _ _ _
    ((map_ne_zero_iff _ (ΓSpecIso _).commRingCatIsoToRingEquiv.symm.injective).2
      Polynomial.X_ne_zero)

/-- Positive dimension: at the origin `x` of `X = 𝔸¹_Ω`, if `2 ≠ 0` in `Ω` then `1 + T` is a square
in `O_{X,x̄}`; it is not a square in the Zariski local ring `O_{X,x} = Ω[T]_(T)`.
Catalogue: nt-con-strictly-local-ring. -/
theorem strictlyLocalRing_affineLine_origin_exists_mul_self_eq_one_add_X (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) :
    let y : (Spec (.of (Polynomial Ω))).GeometricPoint :=
      { field := (Spec (.of (Polynomial Ω))).residueField
          (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Ω))) default)
        hom := (Spec _).fromSpecResidueField _ }
    ∃ z : (Spec (.of (Polynomial Ω))).strictlyLocalRing
        (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Ω))) default), z * z =
    ((pointSmallEtale y.hom).toPresheafFiber (Etale.mk (𝟙 _))
        (Over.homMk (U := Over.mk y.hom) (V := Over.mk (𝟙 _)) y.hom (Category.comp_id _))
        ((Etale.forget _ ⋙ Over.forget _).op ⋙ Scheme.Γ) :
        Γ(_, ⊤) ⟶ (Spec (.of (Polynomial Ω))).strictlyLocalRing
          (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Ω))) default))
      ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv (1 + Polynomial.X)) :=
  exists_mul_self_eq_one_add_X_aux Ω h2 _ (fromSpecResidueField_apply _ _) _

end AffineLine

end AlgebraicGeometry.Scheme
