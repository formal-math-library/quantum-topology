import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Affine schemes of solutions of equations

For a set `s` of polynomials with integral coefficients and a commutative ring `K`, the morphisms
over `Spec K` from a scheme `T` to `solutions K s` are the families of global functions on `T` that
solve the equations `p = 0` for `p` in `s`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MvPolynomial

noncomputable section

namespace ComplementaryLemmas

/-- The algebra over `K` with generators indexed by `σ` and relations with integral coefficients. -/
abbrev EquationAlgebra (K : Type u) [CommRing K] {σ : Type} (s : Set (MvPolynomial σ ℤ)) :
    Type u :=
  MvPolynomial σ K ⧸ Ideal.span (map (Int.castRingHom K) '' s)

/-- The scheme over `K` of the solutions of equations with integral coefficients. -/
def solutions (K : Type u) [CommRing K] {σ : Type} (s : Set (MvPolynomial σ ℤ)) :
    Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (EquationAlgebra K s))))

namespace solutions

variable {K : Type u} [CommRing K] {σ : Type} {s : Set (MvPolynomial σ ℤ)}
  {T T' : Over (Spec (.of K))}

/-- The ring homomorphism of a morphism to the scheme of solutions. -/
def value (f : T ⟶ solutions K s) : EquationAlgebra K s →+* Γ(T.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of (EquationAlgebra K s))).inv ≫ f.left.appTop).hom

/-- The coordinates of a morphism to the scheme of solutions. -/
def coord (f : T ⟶ solutions K s) (i : σ) : Γ(T.left, ⊤) :=
  value f (Ideal.Quotient.mk _ (X i))

/-- The constants as functions on a scheme over `K`. -/
def scalar (T : Over (Spec (.of K))) : K →+* Γ(T.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ T.hom.appTop).hom

theorem value_algebraMap (f : T ⟶ solutions K s) (c : K) :
    value f (algebraMap K _ c) = scalar T c := by
  have h := Over.w f
  have h' := congrArg (fun g => (Scheme.ΓSpecIso (.of K)).inv ≫ Scheme.Hom.appTop g) h
  simp only [Scheme.Hom.comp_appTop] at h'
  have h'' : (Scheme.ΓSpecIso (.of K)).inv ≫ (solutions K s).hom.appTop =
      CommRingCat.ofHom (algebraMap K (EquationAlgebra K s)) ≫
        (Scheme.ΓSpecIso (.of (EquationAlgebra K s))).inv :=
    (Scheme.ΓSpecIso_inv_naturality _).symm
  rw [reassoc_of% h''] at h'
  exact congrArg (fun g => g.hom c) h'

theorem coord_comp (g : T' ⟶ T) (f : T ⟶ solutions K s) (i : σ) :
    coord (g ≫ f) i = g.left.appTop.hom (coord f i) := by
  simp only [coord, value, Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

/-- Two morphisms to the scheme of solutions with the same coordinates agree. -/
theorem hom_ext {f g : T ⟶ solutions K s} (h : ∀ i, coord f i = coord g i) : f = g := by
  refine Over.OverMorphism.ext (ext_to_Spec (R := EquationAlgebra K s) ?_)
  refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext
    (fun c => ?_) fun i => h i))
  exact (value_algebraMap f c).trans (value_algebraMap g c).symm

/-- The coordinates solve the equations. -/
theorem aeval_coord (f : T ⟶ solutions K s) {p : MvPolynomial σ ℤ} (hp : p ∈ s) :
    aeval (coord f) p = 0 := by
  have h : ((value f).comp (Ideal.Quotient.mk _)).comp (map (Int.castRingHom K)) =
      (aeval (coord f) : MvPolynomial σ ℤ →ₐ[ℤ] Γ(T.left, ⊤)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by simp) fun i => by simp [coord]
  have h' := congrArg (fun g => g p) h
  refine h'.symm.trans ?_
  have : Ideal.Quotient.mk (Ideal.span (map (Int.castRingHom K) '' s))
      (map (Int.castRingHom K) p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨p, hp, rfl⟩)
  simp [this]

theorem eval₂Hom_eq_zero {v : σ → Γ(T.left, ⊤)} (hv : ∀ p ∈ s, aeval v p = 0)
    (q : MvPolynomial σ K) (hq : q ∈ Ideal.span (map (Int.castRingHom K) '' s)) :
    eval₂Hom (scalar T) v q = 0 := by
  have h : (eval₂Hom (scalar T) v).comp (map (Int.castRingHom K)) =
      (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] Γ(T.left, ⊤)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by simp) fun i => by simp
  refine (RingHom.mem_ker (f := eval₂Hom (scalar T) v)).1 (Ideal.span_le.2 ?_ hq)
  rintro _ ⟨p, hp, rfl⟩
  exact (congrArg (fun g => g p) h).trans (hv p hp)

/-- The ring homomorphism of given coordinates that solve the equations. -/
def lift (v : σ → Γ(T.left, ⊤)) (hv : ∀ p ∈ s, aeval v p = 0) :
    CommRingCat.of (EquationAlgebra K s) ⟶ Γ(T.left, ⊤) :=
  CommRingCat.ofHom (Ideal.Quotient.lift _ (eval₂Hom (scalar T) v) (eval₂Hom_eq_zero hv))

theorem ΓSpecIso_inv_appTop {X : Scheme.{u}} {A : CommRingCat.{u}} (φ : A ⟶ Γ(X, ⊤)) :
    (Scheme.ΓSpecIso A).inv ≫ (X.toSpecΓ ≫ Spec.map φ).appTop = φ := by
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality,
    Iso.inv_hom_id_assoc]

theorem toSpecΓ_scalar (T : Over (Spec (.of K))) :
    T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (scalar T)) = T.hom := by
  refine ext_to_Spec (R := K) ((ΓSpecIso_inv_appTop _).trans ?_)
  exact CommRingCat.ofHom_hom _

theorem algebraMap_lift (v : σ → Γ(T.left, ⊤)) (hv : ∀ p ∈ s, aeval v p = 0) :
    CommRingCat.ofHom (algebraMap K (EquationAlgebra K s)) ≫ lift v hv =
      CommRingCat.ofHom (scalar T) :=
  CommRingCat.hom_ext (RingHom.ext fun c => eval₂_C _ _ c)

/-- The morphism to the scheme of solutions with given coordinates. -/
def mk (v : σ → Γ(T.left, ⊤)) (hv : ∀ p ∈ s, aeval v p = 0) : T ⟶ solutions K s :=
  Over.homMk (T.left.toSpecΓ ≫ Spec.map (lift v hv)) (by
    refine Eq.trans ?_ (toSpecΓ_scalar T)
    rw [← algebraMap_lift v hv, Spec.map_comp, ← Category.assoc]
    rfl)

@[simp]
theorem coord_mk (v : σ → Γ(T.left, ⊤)) (hv : ∀ p ∈ s, aeval v p = 0) (i : σ) :
    coord (mk v hv) i = v i :=
  (congrArg (fun g => g.hom (Ideal.Quotient.mk _ (X i))) (ΓSpecIso_inv_appTop (lift v hv))).trans
    (eval₂_X _ _ i)

end solutions

end ComplementaryLemmas
