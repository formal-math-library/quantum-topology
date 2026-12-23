import Canon.AlgebraicGeometry.AbelianVariety.Polarization
import Canon.Lemmas.ClassicalLanglands.Picard.RigidifiedKernel
import Canon.Lemmas.StatementNotions.AmpleGenerator.AmplePullback

/-!
# Transposes, biduality and inverse images of polarizations

Homomorphisms into the dual `A^∨` are determined by the inverse images of the Poincaré bundle. So
the transpose `f^∨` of a homomorphism `f` and the map `φ_L` of a sheaf `L` are unique, `f ↦ f^∨`
reverses composition, the canonical maps `A → A^∨∨` are natural, `φ_L` is symmetric and
`φ_{f^*L} = f^∨ ∘ φ_L ∘ f`.

## Main results

* `ComplementaryLemmas.Duals.isTranspose_unique`, `ComplementaryLemmas.Duals.isPolarizationHom_unique`.
* `ComplementaryLemmas.Duals.comp_transpose_eq`: `φ_L` is symmetric.
* `ComplementaryLemmas.Duals.comp_bidual_eq`: the canonical maps `A → A^∨∨` are natural.
* `ComplementaryLemmas.Duals.isPolarizationHom_comp`: `φ_{f^*L} = f^∨ ∘ φ_L ∘ f`.
* `ComplementaryLemmas.Duals.exists_homQ_comp`: inverse images of polarizations along homomorphisms with
  finite kernel, for example on abelian subvarieties, are polarizations.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Scheme.LineClass
open scoped TensorProduct

namespace ComplementaryLemmas.Duals

variable {K : Type u} [Field K] {A A' A'' B B' B'' C C' : Over (Spec (.of K))}

/-- The identity is the transpose of the identity. -/
theorem isTranspose_id (P : (A ⊗ A').left.Modules) : IsTranspose P P (𝟙 A) (𝟙 A') :=
  ⟨(Scheme.Modules.pullbackCongr (by rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight])).app P⟩

/-- The transpose of a composite is the composite of the transposes. -/
theorem isTranspose_comp {P : (A ⊗ A').left.Modules} (hP : P.IsInvertible)
    {Q : (B ⊗ B').left.Modules} (hQ : Q.IsInvertible) {R : (C ⊗ C').left.Modules}
    (hR : R.IsInvertible) {f : A ⟶ B} {f' : B' ⟶ A'} (hf : IsTranspose P Q f f') {g : B ⟶ C}
    {g' : C' ⟶ B'} (hg : IsTranspose Q R g g') : IsTranspose P R (f ≫ g) (g' ≫ f') := by
  have e : along (A ◁ f') (mk _ hP) = along (f ▷ B') (mk _ hQ) := mk_eq_mk_iff.2 hf
  have e' : along (B ◁ g') (mk _ hQ) = along (g ▷ C') (mk _ hR) := mk_eq_mk_iff.2 hg
  refine mk_eq_mk_iff (hL := hP.pullback _) (hM := hR.pullback _) |>.1 ?_
  change along (A ◁ (g' ≫ f')) (mk _ hP) = along ((f ≫ g) ▷ C') (mk _ hR)
  calc
    _ = along (A ◁ g') (along (A ◁ f') (mk _ hP)) := by
      rw [MonoidalCategory.whiskerLeft_comp, along_along]
    _ = along (f ▷ C') (along (B ◁ g') (mk _ hQ)) := by
      rw [e, along_along, along_along, whisker_exchange]
    _ = _ := by rw [e', comp_whiskerRight, along_along]

variable [GrpObj A]

/-- Maps into the dual are determined by the inverse images of the Poincaré bundle. -/
theorem hom_ext_of_iso [IsAbelianVariety A] {P : RigidifiedLineBundle η[A] A'}
    (h : IsDualAbelianVariety A A' P) {T : Over (Spec (.of K))} {f g : T ⟶ A'}
    (e : Nonempty ((Scheme.Modules.pullback (A ◁ f).left).obj P.bundle.1 ≅
      (Scheme.Modules.pullback (A ◁ g).left).obj P.bundle.1)) : f = g :=
  (h.universal T (P.pullback g) (h.hasPicZeroFibres.pullback g)).unique
    (FurtherNotions.RigidifiedPicard.isomorphic_iff.2 e) (.refl _)

/-- The transpose of a homomorphism is unique. -/
theorem isTranspose_unique [IsAbelianVariety A] {P : RigidifiedLineBundle η[A] A'}
    (h : IsDualAbelianVariety A A' P) {Q : (B ⊗ B').left.Modules} {f : A ⟶ B} {g g' : B' ⟶ A'}
    (hg : IsTranspose P.bundle.1 Q f g) (hg' : IsTranspose P.bundle.1 Q f g') : g = g' :=
  hom_ext_of_iso h ⟨hg.some ≪≫ hg'.some.symm⟩

/-- The map `φ_L` of an invertible sheaf `L` is unique. -/
theorem isPolarizationHom_unique [IsAbelianVariety A] {P : RigidifiedLineBundle η[A] A'}
    (h : IsDualAbelianVariety A A' P) {L : A.left.Modules} (hL : L.IsInvertible) {φ φ' : A ⟶ A'}
    (hφ : IsPolarizationHom P.bundle.1 L φ) (hφ' : IsPolarizationHom P.bundle.1 L φ') : φ = φ' := by
  refine hom_ext_of_iso h (mk_eq_mk_iff (hL := P.bundle.2.pullback _)
    (hM := P.bundle.2.pullback _) |>.1 ?_)
  have e := mk_eq_mk_iff (hL := hL.pullback _) (hM := (P.bundle.2.pullback _).tensorObj
    ((hL.pullback _).tensorObj (hL.pullback _))) |>.2 hφ
  have e' := mk_eq_mk_iff (hL := hL.pullback _) (hM := (P.bundle.2.pullback _).tensorObj
    ((hL.pullback _).tensorObj (hL.pullback _))) |>.2 hφ'
  exact mul_right_cancel (b := mk _ ((hL.pullback _).tensorObj (hL.pullback _)))
    (e.symm.trans e')

/-- `φ_{f^*L} = f^∨ ∘ φ_L ∘ f` for a homomorphism `f`. -/
theorem isPolarizationHom_comp [GrpObj B] {P : (A ⊗ A').left.Modules} (hP : P.IsInvertible)
    {Q : (B ⊗ B').left.Modules} (hQ : Q.IsInvertible) {f : A ⟶ B} [IsMonHom f] {g : B' ⟶ A'}
    (hg : IsTranspose P Q f g) {L : B.left.Modules} (hL : L.IsInvertible) {φ : B ⟶ B'}
    (hφ : IsPolarizationHom Q L φ) :
    IsPolarizationHom P ((Scheme.Modules.pullback f.left).obj L) (f ≫ φ ≫ g) := by
  have e : along μ[B] (mk L hL) = along (B ◁ φ) (mk Q hQ) *
      (along (fst B B) (mk L hL) * along (snd B B) (mk L hL)) :=
    mk_eq_mk_iff.2 hφ
  have e' : along (A ◁ g) (mk P hP) = along (f ▷ B') (mk Q hQ) := mk_eq_mk_iff.2 hg
  refine mk_eq_mk_iff (hL := (hL.pullback f.left).pullback _)
    (hM := (hP.pullback _).tensorObj (((hL.pullback f.left).pullback _).tensorObj
      ((hL.pullback f.left).pullback _))) |>.1 ?_
  change along μ[A] (along f (mk L hL)) = along (A ◁ (f ≫ φ ≫ g)) (mk P hP) *
      (along (fst A A) (along f (mk L hL)) * along (snd A A) (along f (mk L hL)))
  have h := congrArg (along (f ⊗ₘ f)) e
  have hs : (f ⊗ₘ f) ≫ B ◁ φ = A ◁ (f ≫ φ) ≫ f ▷ B' := by
    rw [← id_tensorHom, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.comp_id, Category.id_comp]
  have hg' : along (A ◁ (f ≫ φ ≫ g)) (mk P hP) =
      along (A ◁ (f ≫ φ)) (along (f ▷ B') (mk Q hQ)) := by
    rw [← e', along_along, ← MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [along_mul, along_along, tensorHom_fst, tensorHom_snd, hs, ← IsMonHom.mul_hom] at h
  rw [hg', along_along, along_along, along_along, along_along, h]

/-- The sheaf `(1 × φ_L)^*P` on `A × A` is symmetric. -/
theorem along_swap [IsCommMonObj A] {P : (A ⊗ A').left.Modules} (hP : P.IsInvertible)
    {L : A.left.Modules} (hL : L.IsInvertible) {φ : A ⟶ A'} (hφ : IsPolarizationHom P L φ) :
    along (β_ A A).hom (along (A ◁ φ) (mk P hP)) = along (A ◁ φ) (mk P hP) := by
  have e : along μ[A] (mk L hL) = along (A ◁ φ) (mk P hP) *
      (along (fst A A) (mk L hL) * along (snd A A) (mk L hL)) :=
    mk_eq_mk_iff.2 hφ
  have h := congrArg (along (β_ A A).hom) e
  rw [along_mul, along_mul, along_along, along_along _ (fst A A), along_along _ (snd A A),
    braiding_hom_fst, braiding_hom_snd, IsCommMonObj.mul_comm, e, mul_comm (along (snd A A) _)] at h
  exact (mul_right_cancel h).symm

/-- The map `φ_L` is symmetric: `φ_L^∨ ∘ κ = φ_L` for the canonical map `κ : A → A^∨∨`. -/
theorem comp_transpose_eq [IsCommMonObj A] [IsAbelianVariety A] {P : RigidifiedLineBundle η[A] A'}
    (h : IsDualAbelianVariety A A' P) {P' : (A' ⊗ A'').left.Modules} (hP' : P'.IsInvertible)
    {κ : A ⟶ A''} (hκ : Nonempty ((Scheme.Modules.pullback (A' ◁ κ).left).obj P' ≅
      (Scheme.Modules.pullback (β_ A' A).hom.left).obj P.bundle.1))
    {L : A.left.Modules} (hL : L.IsInvertible) {φ : A ⟶ A'}
    (hφ : IsPolarizationHom P.bundle.1 L φ) {g : A'' ⟶ A'} (hg : IsTranspose P.bundle.1 P' φ g) :
    κ ≫ g = φ := by
  refine hom_ext_of_iso h (mk_eq_mk_iff (hL := P.bundle.2.pullback _)
    (hM := P.bundle.2.pullback _) |>.1 ?_)
  have e : along (A' ◁ κ) (mk P' hP') = along (β_ A' A).hom (mk _ P.bundle.2) := mk_eq_mk_iff.2 hκ
  have e' : along (A ◁ g) (mk _ P.bundle.2) = along (φ ▷ A'') (mk P' hP') := mk_eq_mk_iff.2 hg
  change along (A ◁ (κ ≫ g)) (mk _ P.bundle.2) = along (A ◁ φ) (mk _ P.bundle.2)
  rw [MonoidalCategory.whiskerLeft_comp, ← along_along, e', along_along, whisker_exchange,
    ← along_along, e, along_along, BraidedCategory.braiding_naturality_left, ← along_along,
    along_swap _ hL hφ]

omit [GrpObj A] in
/-- The canonical maps `κ` are natural: `κ_B ∘ f = f^∨∨ ∘ κ_A`. -/
theorem comp_bidual_eq [GrpObj B'] [IsAbelianVariety B'] {P : (A ⊗ A').left.Modules}
    (hP : P.IsInvertible) {P' : (A' ⊗ A'').left.Modules} (hP' : P'.IsInvertible)
    {Q : (B ⊗ B').left.Modules} (hQ : Q.IsInvertible) {Q' : RigidifiedLineBundle η[B'] B''}
    (h : IsDualAbelianVariety B' B'' Q') {κ : A ⟶ A''}
    (hκ : Nonempty ((Scheme.Modules.pullback (A' ◁ κ).left).obj P' ≅
      (Scheme.Modules.pullback (β_ A' A).hom.left).obj P)) {κ' : B ⟶ B''}
    (hκ' : Nonempty ((Scheme.Modules.pullback (B' ◁ κ').left).obj Q'.bundle.1 ≅
      (Scheme.Modules.pullback (β_ B' B).hom.left).obj Q)) {f : A ⟶ B} {f' : B' ⟶ A'}
    (hf : IsTranspose P Q f f') {f'' : A'' ⟶ B''} (hf' : IsTranspose Q'.bundle.1 P' f' f'') :
    f ≫ κ' = κ ≫ f'' := by
  refine hom_ext_of_iso h (mk_eq_mk_iff (hL := Q'.bundle.2.pullback _)
    (hM := Q'.bundle.2.pullback _) |>.1 ?_)
  have e : along (A' ◁ κ) (mk P' hP') = along (β_ A' A).hom (mk _ hP) := mk_eq_mk_iff.2 hκ
  have e' : along (B' ◁ κ') (mk _ Q'.bundle.2) = along (β_ B' B).hom (mk _ hQ) :=
    mk_eq_mk_iff.2 hκ'
  have i : along (A ◁ f') (mk _ hP) = along (f ▷ B') (mk _ hQ) := mk_eq_mk_iff.2 hf
  have i' : along (B' ◁ f'') (mk _ Q'.bundle.2) = along (f' ▷ A'') (mk _ hP') := mk_eq_mk_iff.2 hf'
  change along (B' ◁ (f ≫ κ')) (mk _ Q'.bundle.2) = along (B' ◁ (κ ≫ f'')) (mk _ Q'.bundle.2)
  calc
    _ = along (B' ◁ f) (along (B' ◁ κ') (mk _ Q'.bundle.2)) := by
      rw [MonoidalCategory.whiskerLeft_comp, along_along]
    _ = along (β_ B' A).hom (along (f ▷ B') (mk _ hQ)) := by
      rw [e', along_along, along_along, BraidedCategory.braiding_naturality_right]
    _ = along (f' ▷ A) (along (A' ◁ κ) (mk _ hP')) := by
      rw [← i, e, along_along, along_along, BraidedCategory.braiding_naturality_left]
    _ = along (B' ◁ κ) (along (B' ◁ f'') (mk _ Q'.bundle.2)) := by
      rw [i', along_along, along_along, whisker_exchange]
    _ = _ := by rw [MonoidalCategory.whiskerLeft_comp, along_along]

/-- Composition in the isogeny category, on homomorphisms. -/
theorem tmul_comp_tmul {A B C : IsogenyCategory K ℚ} (f : HomGroup A.toOver B.toOver)
    (g : HomGroup B.toOver C.toOver) :
    CategoryStruct.comp (X := A) (Y := B) (Z := C) ((1 : ℚ) ⊗ₜ[ℤ] f) ((1 : ℚ) ⊗ₜ[ℤ] g) =
      (1 : ℚ) ⊗ₜ[ℤ] HomGroup.mk (f.hom ≫ g.hom) :=
  (IsogenyCategory.compR_tmul 1 1 g f).trans (by rw [_root_.mul_one])

/-- A polarization is a rational multiple of the map `φ_L` of an ample sheaf. -/
theorem exists_eq_smul_toHom {A : IsogenyCategory K ℚ} {N : NeronSeveri A} {φ : A ⟶ N.dual}
    (hφ : ∃ q, N.IsPolarization q ∧ N.homQ q = φ) :
    ∃ (n : ℕ) (L : A.toOver.left.Modules) (hL : L.IsInvertible),
      0 < n ∧ StatementNotions.IsAmple L ∧
        φ = (n : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] N.toHom (N.classOf (.mk L hL)) : A ⟶ N.dual) := by
  obtain ⟨q, ⟨n, hn, _, ⟨L, hL, hL', rfl⟩, h⟩, rfl⟩ := hφ
  refine ⟨n, L, hL, hn, hL', ?_⟩
  have e : N.homQ ((1 : ℚ) ⊗ₜ N.classOf (.mk L hL)) =
    ((1 : ℚ) ⊗ₜ[ℤ] N.toHom (N.classOf (.mk L hL)) : A ⟶ N.dual) := LinearMap.baseChange_tmul _ _ _
  rw [← e, ← h, ← Nat.cast_smul_eq_nsmul ℚ, map_smul, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]

/-- Inverse images of polarizations along affine homomorphisms are polarizations: those of ample
sheaves are ample. Homomorphisms with finite kernel are affine, for example the inclusions of
abelian subvarieties. -/
theorem exists_homQ_comp {A B : IsogenyCategory K ℚ} {N : NeronSeveri A} {M : NeronSeveri B}
    (f : HomGroup A.toOver B.toOver) [IsAffineHom f.hom.left]
    {g : HomGroup M.dual.toOver N.dual.toOver}
    (hg : IsTranspose N.poincare.bundle.1 M.poincare.bundle.1 f.hom g.hom) {φ : B ⟶ M.dual}
    (hφ : ∃ q, M.IsPolarization q ∧ M.homQ q = φ) :
    ∃ q, N.IsPolarization q ∧ N.homQ q =
      ((1 : ℚ) ⊗ₜ[ℤ] f : A ⟶ B) ≫ φ ≫ ((1 : ℚ) ⊗ₜ[ℤ] g : M.dual ⟶ N.dual) := by
  obtain ⟨n, L, hL, hn, hL', rfl⟩ := exists_eq_smul_toHom hφ
  have hL₁ := hL.pullback f.hom.left
  have e : N.toHom (N.classOf (.mk _ hL₁)) =
      HomGroup.mk (f.hom ≫ (M.toHom (M.classOf (.mk L hL))).hom ≫ g.hom) :=
    HomGroup.ext (isPolarizationHom_unique N.isDual hL₁ (N.isPolarizationHom _ hL₁)
      (isPolarizationHom_comp N.poincare.bundle.2 M.poincare.bundle.2 hg hL
        (M.isPolarizationHom L hL)))
  refine ⟨(n : ℚ)⁻¹ • (1 : ℚ) ⊗ₜ N.classOf (.mk _ hL₁), ⟨n, hn, _, ⟨_, hL₁, hL'.pullback _, rfl⟩,
    ?_⟩, ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'),
      one_smul]
  · have e₀ : N.homQ ((1 : ℚ) ⊗ₜ N.classOf (.mk _ hL₁)) =
      ((1 : ℚ) ⊗ₜ[ℤ] N.toHom (N.classOf (.mk _ hL₁)) : A ⟶ N.dual) :=
        LinearMap.baseChange_tmul _ _ _
    rw [map_smul, e₀, e, Linear.smul_comp, Linear.comp_smul, tmul_comp_tmul, tmul_comp_tmul]
    rfl

end ComplementaryLemmas.Duals
