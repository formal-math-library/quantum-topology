import Canon.AlgebraicGeometry.Group.Algebraic.LieAlgebra.Tangent

universe u

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.LieBracket

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints

variable {K : Type u} [Field K]

/-- The `K`-algebra map `K[ε₁, ε₂] → K[ε]`, `ε₁ ↦ 0`, `ε₂ ↦ ε`. -/
def kill₁ : CommAlgCat.of K (DualNumber₂ K) ⟶ CommAlgCat.of K (DualNumber K) :=
  CommAlgCat.ofHom (DualNumber.lift ⟨((Algebra.ofId K (DualNumber K)).comp
    (TrivSqZeroExt.fstHom K K K), DualNumber.eps), DualNumber.eps_mul_eps,
    fun _ => Commute.all _ _⟩)

/-- The `K`-algebra map `K[ε₁, ε₂] → K[ε]`, `ε₁ ↦ ε`, `ε₂ ↦ 0`. -/
def kill₂ : CommAlgCat.of K (DualNumber₂ K) ⟶ CommAlgCat.of K (DualNumber K) :=
  CommAlgCat.ofHom (TrivSqZeroExt.fstHom K (DualNumber K) (DualNumber K))

/-- The `K`-algebra map `K[ε] → K[ε]`, `ε ↦ 0`. -/
abbrev zeroEps : CommAlgCat.of K (DualNumber K) ⟶ CommAlgCat.of K (DualNumber K) :=
  CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ≫ CommAlgCat.ofHom (Algebra.ofId K (DualNumber K))

/-- The coordinates of `kill₁ z`: `ε₁` goes to `0`. -/
theorem fst_kill₁ (z : DualNumber₂ K) : (kill₁.hom z).fst = z.fst.fst := by
  simp [kill₁, DualNumber.lift_apply_apply, TrivSqZeroExt.algebraMap_eq_inl]

/-- The coordinates of `kill₁ z`: `ε₂` goes to `ε`. -/
theorem snd_kill₁ (z : DualNumber₂ K) : (kill₁.hom z).snd = z.snd.fst := by
  simp [kill₁, DualNumber.lift_apply_apply, TrivSqZeroExt.algebraMap_eq_inl]

/-- `ε ↦ ε₁` then `ε₂ ↦ 0` is the identity of `K[ε]`. -/
theorem epsTo_eps₁_kill₂ : epsTo (K := K) eps₁ eps₁_mul_self ≫ kill₂ = 𝟙 _ :=
  CommAlgCat.hom_ext (DualNumber.algHom_ext (by simp [epsTo, kill₂, eps₁]))

/-- `ε ↦ ε₂` then `ε₂ ↦ 0` is `ε ↦ 0`. -/
theorem epsTo_eps₂_kill₂ : epsTo (K := K) eps₂ eps₂_mul_self ≫ kill₂ = zeroEps :=
  CommAlgCat.hom_ext (DualNumber.algHom_ext (by simp [epsTo, kill₂, eps₂]))

/-- `ε ↦ ε₁` then `ε₁ ↦ 0` is `ε ↦ 0`. -/
theorem epsTo_eps₁_kill₁ : epsTo (K := K) eps₁ eps₁_mul_self ≫ kill₁ = zeroEps :=
  CommAlgCat.hom_ext (DualNumber.algHom_ext (by simp [epsTo, kill₁, eps₁]))

/-- `ε ↦ ε₂` then `ε₂ ↦ ε` is the identity of `K[ε]`. -/
theorem epsTo_eps₂_kill₁ : epsTo (K := K) eps₂ eps₂_mul_self ≫ kill₁ = 𝟙 _ :=
  CommAlgCat.hom_ext (DualNumber.algHom_ext (by simp [epsTo, kill₁, eps₂]))

/-- The coordinates of `a + bε` pushed along `ε ↦ ε₁ ε₂`: no `ε₁` part. -/
theorem fst_snd_epsTo_eps₁₂ (a : DualNumber K) :
    ((epsTo (eps₁₂ (K := K)) eps₁₂_mul_self).hom a).fst.snd = 0 := by
  simp [epsTo, DualNumber.lift_apply_apply, eps₁₂, eps₁, eps₂, Algebra.ofId_apply,
    algebraMap_dualNumber₂]

/-- The coordinates of `a + bε` pushed along `ε ↦ ε₁ ε₂`: no `ε₂` part. -/
theorem snd_fst_epsTo_eps₁₂ (a : DualNumber K) :
    ((epsTo (eps₁₂ (K := K)) eps₁₂_mul_self).hom a).snd.fst = 0 := by
  simp [epsTo, DualNumber.lift_apply_apply, eps₁₂, eps₁, eps₂, Algebra.ofId_apply,
    algebraMap_dualNumber₂]

/-- The `K`-algebra map `A → K[ε]`, `f ↦ c₀(φ f) + c₁₂(φ f) ε`, of a map `φ : A → K[ε₁, ε₂]`
with no `ε₁` and no `ε₂` parts. -/
def mixedPart {A : Type u} [CommRing A] [Algebra K A] (φ : A →ₐ[K] DualNumber₂ K)
    (h₁ : ∀ f, (φ f).fst.snd = 0) (h₂ : ∀ f, (φ f).snd.fst = 0) : A →ₐ[K] DualNumber K where
  toFun f := TrivSqZeroExt.inl (c₀ (φ f)) + TrivSqZeroExt.inr (c₁₂ (φ f))
  map_one' := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [c₀, c₁₂]
  map_mul' f g := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [c₀]
    · simp [c₀, c₁₂, TrivSqZeroExt.snd_mul, h₁, h₂]
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [c₀, c₁₂]
  map_add' f g := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [c₀, c₁₂]
  commutes' r := by
    refine TrivSqZeroExt.ext ?_ ?_ <;>
      simp [c₀, c₁₂, algebraMap_dualNumber₂, TrivSqZeroExt.algebraMap_eq_inl]

/-- `mixedPart φ` pushed along `ε ↦ ε₁ ε₂` is `φ` again. -/
theorem epsTo_eps₁₂_mixedPart {A : Type u} [CommRing A] [Algebra K A]
    (φ : A →ₐ[K] DualNumber₂ K) (h₁ : ∀ f, (φ f).fst.snd = 0) (h₂ : ∀ f, (φ f).snd.fst = 0)
    (f : A) : (epsTo (eps₁₂ (K := K)) eps₁₂_mul_self).hom (mixedPart φ h₁ h₂ f) = φ f := by
  refine TrivSqZeroExt.ext (TrivSqZeroExt.ext ?_ ?_) (TrivSqZeroExt.ext ?_ ?_)
  · exact (c₀_epsTo_eps₁₂ _).trans (by simp [mixedPart, c₀])
  · rw [fst_snd_epsTo_eps₁₂, h₁]
  · rw [snd_fst_epsTo_eps₁₂, h₂]
  · exact (c₁₂_epsTo_eps₁₂ _).trans (by simp [mixedPart, c₁₂])

section

variable (G : CommAlgCat.{u} K ⥤ GrpCat.{u})

/-- `G(ε ↦ 0)` kills `Lie(G)`. -/
theorem map_zeroEps_lie (x : lieAlgebra G) : (G.map zeroEps).hom x.1 = 1 := by
  rw [Functor.map_comp, GrpCat.comp_apply, MonoidHom.mem_ker.mp x.2, map_one]

/-- The group commutator `x(ε₁) y(ε₂) x(ε₁)⁻¹ y(ε₂)⁻¹` in `G(K[ε₁, ε₂])`. -/
def commutator (x y : lieAlgebra G) : G.obj (.of K (DualNumber₂ K)) :=
  push G (eps₁ (K := K)) eps₁_mul_self x * push G (eps₂ (K := K)) eps₂_mul_self y *
    (push G (eps₁ (K := K)) eps₁_mul_self x)⁻¹ * (push G (eps₂ (K := K)) eps₂_mul_self y)⁻¹

/-- The commutator dies under `ε₂ ↦ 0`. -/
theorem map_kill₂_commutator (x y : lieAlgebra G) : (G.map kill₂).hom (commutator G x y) = 1 := by
  have h₁ : (G.map kill₂).hom (push G (eps₁ (K := K)) eps₁_mul_self x) = x.1 := by
    rw [push, ← GrpCat.comp_apply, ← Functor.map_comp, epsTo_eps₁_kill₂,
      CategoryTheory.Functor.map_id,
      GrpCat.id_apply]
  have h₂ : (G.map kill₂).hom (push G (eps₂ (K := K)) eps₂_mul_self y) = 1 := by
    rw [push, ← GrpCat.comp_apply, ← Functor.map_comp, epsTo_eps₂_kill₂, map_zeroEps_lie]
  rw [commutator, map_mul, map_mul, map_mul, map_inv, map_inv, h₁, h₂]
  group

/-- The commutator dies under `ε₁ ↦ 0`. -/
theorem map_kill₁_commutator (x y : lieAlgebra G) : (G.map kill₁).hom (commutator G x y) = 1 := by
  have h₁ : (G.map kill₁).hom (push G (eps₁ (K := K)) eps₁_mul_self x) = 1 := by
    rw [push, ← GrpCat.comp_apply, ← Functor.map_comp, epsTo_eps₁_kill₁, map_zeroEps_lie]
  have h₂ : (G.map kill₁).hom (push G (eps₂ (K := K)) eps₂_mul_self y) = y.1 := by
    rw [push, ← GrpCat.comp_apply, ← Functor.map_comp, epsTo_eps₂_kill₁,
      CategoryTheory.Functor.map_id,
      GrpCat.id_apply]
  rw [commutator, map_mul, map_mul, map_mul, map_inv, map_inv, h₁, h₂]
  group

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The map `O(G) → K[ε]` of `1 ∈ G(K[ε])` is `f ↦ f(1)`, a constant. -/
theorem homEquiv_symm_one_apply (f : (G ⋙ forget GrpCat).coreprX) :
    ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
        (1 : G.obj (.of K (DualNumber K)))).hom f =
      TrivSqZeroExt.inl
        (((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj (.of K K))).hom f) := by
  have h : (1 : G.obj (.of K (DualNumber K))) =
      (G.map (CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)))).hom 1 := (map_one _).symm
  rw [h, homEquiv_symm_map]
  rfl

/-- The map `O(G) → K[ε₁, ε₂]` of the commutator of `x` and `y`. -/
abbrev commutatorMap (x y : lieAlgebra G) :
    (G ⋙ forget GrpCat).coreprX →ₐ[K] DualNumber₂ K :=
  ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (commutator G x y)).hom

/-- The commutator's map has constant part `f(1)`. -/
theorem fst_fst_commutatorMap (x y : lieAlgebra G) (f : (G ⋙ forget GrpCat).coreprX) :
    (commutatorMap G x y f).fst.fst =
      ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj (.of K K))).hom f := by
  have h := homEquiv_symm_map G (commutator G x y) kill₂ f
  rw [map_kill₂_commutator, homEquiv_symm_one_apply] at h
  exact (congrArg TrivSqZeroExt.fst h).symm

/-- The commutator's map has no `ε₁` part. -/
theorem fst_snd_commutatorMap (x y : lieAlgebra G) (f : (G ⋙ forget GrpCat).coreprX) :
    (commutatorMap G x y f).fst.snd = 0 := by
  have h := homEquiv_symm_map G (commutator G x y) kill₂ f
  rw [map_kill₂_commutator, homEquiv_symm_one_apply] at h
  exact (congrArg TrivSqZeroExt.snd h).symm

/-- The commutator's map has no `ε₂` part. -/
theorem snd_fst_commutatorMap (x y : lieAlgebra G) (f : (G ⋙ forget GrpCat).coreprX) :
    (commutatorMap G x y f).snd.fst = 0 := by
  have h := homEquiv_symm_map G (commutator G x y) kill₁ f
  rw [map_kill₁_commutator, homEquiv_symm_one_apply] at h
  have h' := congrArg TrivSqZeroExt.snd h
  rw [snd_kill₁, TrivSqZeroExt.snd_inl] at h'
  exact h'.symm

/-- The map `O(G) → K[ε]` of the bracket: the `ε₁ ε₂`-part of the commutator's map. -/
def bracketMap (x y : lieAlgebra G) :
    CommAlgCat.of K (G ⋙ forget GrpCat).coreprX ⟶ CommAlgCat.of K (DualNumber K) :=
  CommAlgCat.ofHom (mixedPart (commutatorMap G x y) (fst_snd_commutatorMap G x y)
    (snd_fst_commutatorMap G x y))

/-- The bracket map followed by `ε ↦ 0` is the map of `1 ∈ G(K)`. -/
theorem bracketMap_fst (x y : lieAlgebra G) :
    bracketMap G x y ≫ CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) =
      (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj (.of K K)) :=
  CommAlgCat.hom_ext (AlgHom.ext fun f => by
    simpa [bracketMap, mixedPart, c₀] using fst_fst_commutatorMap G x y f)

/-- The Lie bracket `[x, y] ∈ Lie(G)`, the point of `G(K[ε])` whose map is `bracketMap`. -/
def bracket (x y : lieAlgebra G) : lieAlgebra G :=
  ⟨(G ⋙ forget GrpCat).corepresentableBy.homEquiv (bracketMap G x y), by
    refine MonoidHom.mem_ker.mpr ?_
    refine ((G ⋙ forget GrpCat).corepresentableBy.homEquiv_comp _ _).symm.trans ?_
    rw [bracketMap_fst, Equiv.apply_symm_apply]⟩

/-- `[x, y](ε₁ ε₂)` is the commutator of `x(ε₁)` and `y(ε₂)`. -/
theorem push_bracket (x y : lieAlgebra G) :
    push G (eps₁₂ (K := K)) eps₁₂_mul_self (bracket G x y) = commutator G x y := by
  refine ((G ⋙ forget GrpCat).corepresentableBy.homEquiv_comp _ _).symm.trans ?_
  rw [← Equiv.eq_symm_apply]
  exact CommAlgCat.hom_ext (AlgHom.ext fun f => epsTo_eps₁₂_mixedPart (commutatorMap G x y)
    (fst_snd_commutatorMap G x y) (snd_fst_commutatorMap G x y) f)

/-- `bracket` is the commutator bracket of `Lie(G)`. -/
theorem isCommutatorBracket_bracket : IsCommutatorBracket G (bracket G) :=
  fun x y => (push_bracket G x y).symm

/-- A commutator bracket of `Lie(G)` is `bracket`. -/
theorem eq_bracket_of_isCommutatorBracket {b : lieAlgebra G → lieAlgebra G → lieAlgebra G}
    (hb : IsCommutatorBracket G b) : b = bracket G :=
  funext fun x => funext fun y => push_eps₁₂_injective G
    ((hb x y).symm.trans (isCommutatorBracket_bracket G x y))

end

/-- Piece P2: for affine `G` the commutator bracket exists and is unique. -/
theorem bracketExistsUniqueStatement : BracketExistsUniqueStatement (K := K) := fun G _ =>
  ⟨bracket G, isCommutatorBracket_bracket G, fun _ hb => eq_bracket_of_isCommutatorBracket G hb⟩

end AlgebraicGeometry.AffineGroupScheme.LieBracket

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.LieBracket

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints

variable {K : Type u} [Field K]

/-- Conjugation preserves the group commutator. -/
theorem conj_commutator {M : Type*} [Group M] (g a b : M) :
    g * (a * b * a⁻¹ * b⁻¹) * g⁻¹ =
      g * a * g⁻¹ * (g * b * g⁻¹) * (g * a * g⁻¹)⁻¹ * (g * b * g⁻¹)⁻¹ := by
  group

section

variable (G : CommAlgCat.{u} K ⥤ GrpCat.{u})

/-- The image `g_R ∈ G(R)` of a `K`-point `g`. -/
abbrev pointAt (R : Type u) [CommRing R] [Algebra K R] (g : G.obj (.of K K)) :
    G.obj (.of K R) :=
  (G.map (CommAlgCat.ofHom (Algebra.ofId K R))).hom g

/-- `Ad g` on `Lie(G)` is conjugation by `g_{K[ε]}`. -/
theorem adjoint_val (g : G.obj (.of K K)) (z : lieAlgebra G) :
    (adjoint G g z).1 = pointAt G (DualNumber K) g * z.1 * (pointAt G (DualNumber K) g)⁻¹ :=
  @MulAut.conjNormal_apply _ _ (lieAlgebra G) (MonoidHom.normal_ker _) _ _

/-- Pushing along `ε ↦ e` takes `Ad g z` to the conjugate of `z(e)` by `g_R`. -/
theorem push_adjoint {R : Type u} [CommRing R] [Algebra K R] (e : R) (he : e * e = 0)
    (g : G.obj (.of K K)) (z : lieAlgebra G) :
    push G e he (adjoint G g z) = pointAt G R g * push G e he z * (pointAt G R g)⁻¹ := by
  have h : CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)) ≫ epsTo e he =
      CommAlgCat.ofHom (Algebra.ofId K R) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have hg : (G.map (epsTo e he)).hom (pointAt G (DualNumber K) g) = pointAt G R g := by
    rw [pointAt, ← GrpCat.comp_apply, ← Functor.map_comp, h]
  rw [push, adjoint_val, map_mul, map_mul, map_inv, hg]
  rfl

/-- The commutator of `(Ad g x)(ε₁)` and `(Ad g y)(ε₂)` is the conjugate of that of `x(ε₁)`
and `y(ε₂)`. -/
theorem commutator_adjoint (g : G.obj (.of K K)) (x y : lieAlgebra G) :
    commutator G (adjoint G g x) (adjoint G g y) =
      pointAt G (DualNumber₂ K) g * commutator G x y * (pointAt G (DualNumber₂ K) g)⁻¹ := by
  rw [commutator, commutator, push_adjoint, push_adjoint, conj_commutator]

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- Piece P4a for one `G`: `Ad g` preserves the commutator bracket. -/
theorem adjoint_bracket {b : lieAlgebra G → lieAlgebra G → lieAlgebra G}
    (hb : IsCommutatorBracket G b) (g : G.obj (.of K K)) (x y : lieAlgebra G) :
    adjoint G g (b x y) = b (adjoint G g x) (adjoint G g y) := by
  refine push_eps₁₂_injective G ?_
  rw [push_adjoint, ← hb, ← hb]
  exact (commutator_adjoint G g x y).symm

end

/-- Piece P4a: each `Ad g` preserves the commutator bracket. -/
theorem adjointBracketStatement : AdjointBracketStatement (K := K) :=
  fun G _ _ hb g x y => adjoint_bracket G hb g x y

section

variable {G H : CommAlgCat.{u} K ⥤ GrpCat.{u}} (φ : G ⟶ H)

/-- Pushing along `ε ↦ e` takes `dφ z` to `φ_R (z(e))`. -/
theorem push_differential {R : Type u} [CommRing R] [Algebra K R] (e : R) (he : e * e = 0)
    (z : lieAlgebra G) :
    push H e he (differential φ z) = (φ.app (.of K R)).hom (push G e he z) := by
  have h := congrArg (fun f => f.hom z.1) (φ.naturality (epsTo e he))
  simp only [GrpCat.comp_apply] at h
  exact h.symm

/-- `φ` takes the commutator of `x(ε₁)`, `y(ε₂)` to that of `dφ x`, `dφ y`. -/
theorem commutator_differential (x y : lieAlgebra G) :
    commutator H (differential φ x) (differential φ y) =
      (φ.app (.of K (DualNumber₂ K))).hom (commutator G x y) := by
  rw [commutator, commutator, push_differential, push_differential, map_mul, map_mul, map_mul,
    map_inv, map_inv]

/-- Piece P4b for one `φ`: the differential preserves the commutator brackets. -/
theorem differential_bracket [(H ⋙ forget GrpCat).IsCorepresentable]
    {bG : lieAlgebra G → lieAlgebra G → lieAlgebra G}
    {bH : lieAlgebra H → lieAlgebra H → lieAlgebra H}
    (hG : IsCommutatorBracket G bG) (hH : IsCommutatorBracket H bH) (x y : lieAlgebra G) :
    differential φ (bG x y) = bH (differential φ x) (differential φ y) := by
  refine push_eps₁₂_injective H ?_
  rw [push_differential, ← hG, ← hH]
  exact (commutator_differential φ x y).symm

end

/-- Piece P4b: the differential of `φ : G → H` preserves the commutator brackets. -/
theorem differentialBracketStatement : DifferentialBracketStatement (K := K) :=
  fun _ _ _ _ φ _ _ hG hH x y => differential_bracket φ hG hH x y

end AlgebraicGeometry.AffineGroupScheme.LieBracket
