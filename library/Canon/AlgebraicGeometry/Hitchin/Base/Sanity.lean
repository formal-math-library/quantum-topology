import Canon.AlgebraicGeometry.Hitchin.Base
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.PullbackCarrier

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢]

/-- Twisting a `𝒢`-scheme `V` with the trivial action returns `V`, with `q(l, v) = v`.
Catalogue: nt-con-twists-g-d-t-d-c-d-of-g-t-c-by-the-gm-torsor-of-d. -/
theorem Scheme.Torsor.exists_twist_of_trivial (L : Scheme.Torsor 𝒢 (Over.mk (𝟙 X))) (V : Over X)
    [ModObj 𝒢 V] (hV : ModObj.smul (M := 𝒢) (X := V) = snd 𝒢 V) :
    ∃ (tw : Scheme.Torsor.Twist 𝒢 L V) (e : tw.tot ≅ V), tw.quot ≫ e.hom = snd L.tot V :=
  ⟨{ tot := V
     quot := snd L.tot V
     quot_smul := by simp only [diagonalSMul, hV, lift_snd]
     isIso_descent := by rw [lift_fst_snd]; infer_instance }, Iso.refl V, Category.comp_id _⟩

/-- The twist of the empty scheme is empty (`L → X` is surjective and `L ×_X V_L ≅ L ×_X V`).
Catalogue: nt-con-twists-g-d-t-d-c-d-of-g-t-c-by-the-gm-torsor-of-d. -/
theorem Scheme.Torsor.Twist.isEmpty_tot {L : Scheme.Torsor 𝒢 (Over.mk (𝟙 X))} {V : Over X}
    [ModObj 𝒢 V] (tw : Scheme.Torsor.Twist 𝒢 L V) [IsEmpty V.left] : IsEmpty tw.tot.left := by
  refine ⟨fun t => ?_⟩
  have := tw.isIso_descent
  obtain ⟨l, hl⟩ := L.surjective.surj (tw.tot.hom t)
  have hl' : L.tot.hom l = tw.tot.hom t := by
    rw [← Over.w L.proj]
    simpa only [Over.mk_left, Over.mk_hom, Category.comp_id] using hl
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback l t hl'
  exact IsEmpty.false ((inv (lift (fst L.tot V) tw.quot) ≫ snd L.tot V).left z)

section HitchinModuli

variable {p 𝒢} {𝔤D : Over X} [ModObj 𝒢 𝔤D]

/-- For the trivial `𝒢`-action on `𝔤_D`, a Higgs field is `𝒢`-invariant: `φ(g e) = φ(e)`.
Catalogue: nt-def-hitchin-moduli-space-of-higgs-bundles. -/
theorem HitchinModuli.field_invariant (hV : ModObj.smul (M := 𝒢) (X := 𝔤D) = snd 𝒢 𝔤D)
    (E : HitchinModuli p 𝒢 𝔤D) :
    ModObj.smul (M := 𝒢) (X := E.toBun.torsor.tot) ≫ E.field = snd 𝒢 _ ≫ E.field := by
  rw [IsModHom.smul_hom (A := 𝒢) (f := E.field), hV]
  exact whiskerLeft_snd _ _

/-- For `𝔤_D = X` (zero Lie algebra) a Higgs bundle is determined by its torsor.
Catalogue: nt-def-hitchin-moduli-space-of-higgs-bundles. -/
theorem HitchinModuli.ext_of_isIso [IsIso 𝔤D.hom] {E E' : HitchinModuli p 𝒢 𝔤D}
    (h : E.toBun = E'.toBun) : E = E' := by
  obtain @⟨P, φ, i⟩ := E
  obtain @⟨P', φ', i'⟩ := E'
  subst h
  have hφ : φ = φ' := Over.OverMorphism.ext (by rw [← cancel_mono 𝔤D.hom, Over.w φ, Over.w φ'])
  subst hφ
  cases i
  cases i'
  rfl

/-- `Aut(E, φ)` consists exactly of the automorphisms of `(E, φ)` over `𝟙_T`.
Catalogue: nt-con-automorphism-group-scheme-of-a-higgs-bundle. -/
theorem HitchinModuli.mem_aut_iff (E : HitchinModuli p 𝒢 𝔤D) (h : Aut E) :
    h ∈ E.aut ↔ Bun.Hom.base (HitchinModuli.Hom.toHom h.hom) = 𝟙 _ := by
  rw [HitchinModuli.aut, MonoidHom.mem_ker]
  exact ⟨fun h1 => congrArg Iso.hom h1, fun h1 => Iso.ext h1⟩

/-- If `T` has no automorphism over `S` but the identity (e.g. `T = S`), `Aut(E, φ)` is every
automorphism of `(E, φ)` in `M`.
Catalogue: nt-con-automorphism-group-scheme-of-a-higgs-bundle. -/
theorem HitchinModuli.aut_eq_top (E : HitchinModuli p 𝒢 𝔤D)
    [Subsingleton (E.toBun.base ⟶ E.toBun.base)] : E.aut = ⊤ :=
  eq_top_iff.2 fun h _ => (HitchinModuli.mem_aut_iff E h).2 (Subsingleton.elim _ _)

/-- On a `𝒢`-torsor `E → Y` with a section `s`, the `𝒢`-equivariant maps `E → V` to an `X`-scheme
`V` with the trivial action are the maps `Y → V`, by `φ ↦ φ ∘ s` (inverse `ψ ↦ ψ ∘ π_E`). For
`𝒢 = GL₁` and `𝔤_D = 𝔸¹_X` (trivial adjoint action, `D = 0`) the Higgs fields on the trivial
bundle over `X ×_S T` are the functions `X ×_S T → 𝔸¹`.
Catalogue: nt-def-hitchin-moduli-space-of-higgs-bundles. -/
theorem HitchinModuli.exists_fieldEquiv_of_section {Y V : Over X} [ModObj 𝒢 V]
    (hV : ModObj.smul (M := 𝒢) (X := V) = snd 𝒢 V) (E : Scheme.Torsor 𝒢 Y) (s : Y ⟶ E.tot)
    (hs : s ≫ E.proj = 𝟙 Y) :
    ∃ e : {φ : E.tot ⟶ V // IsModHom 𝒢 φ} ≃ (Y ⟶ V), ∀ φ, e φ = s ≫ φ.1 := by
  have key : ∀ φ : E.tot ⟶ V, IsModHom 𝒢 φ → E.proj ≫ s ≫ φ = φ := by
    intro φ hφ
    have := E.isIso_act
    let k : E.tot ⟶ pullback E.proj E.proj := pullback.lift (𝟙 _) (E.proj ≫ s)
      (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id])
    let m := k ≫ inv (pullback.lift (ModObj.smul (M := 𝒢) (X := E.tot)) (snd 𝒢 E.tot)
      E.smul_proj)
    have hm : m ≫ pullback.lift (ModObj.smul (M := 𝒢) (X := E.tot)) (snd 𝒢 E.tot)
        E.smul_proj = k := by
      simp only [m, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have h1 : m ≫ ModObj.smul (M := 𝒢) (X := E.tot) = 𝟙 _ := by
      simpa only [Category.assoc, pullback.lift_fst, k] using hm =≫ pullback.fst _ _
    have h2 : m ≫ snd 𝒢 E.tot = E.proj ≫ s := by
      simpa only [Category.assoc, pullback.lift_snd, k] using hm =≫ pullback.snd _ _
    have hinv : ModObj.smul (M := 𝒢) (X := E.tot) ≫ φ = snd 𝒢 E.tot ≫ φ := by
      rw [IsModHom.smul_hom (A := 𝒢) (f := φ), hV]
      exact whiskerLeft_snd _ _
    calc E.proj ≫ s ≫ φ = m ≫ ModObj.smul (M := 𝒢) (X := E.tot) ≫ φ := by
          rw [hinv, ← Category.assoc m, h2, Category.assoc]
      _ = φ := by rw [← Category.assoc, h1, Category.id_comp]
  refine ⟨{ toFun := fun φ => s ≫ φ.1
            invFun := fun ψ => ⟨E.proj ≫ ψ, ⟨?_⟩⟩
            left_inv := fun φ => Subtype.ext (key φ.1 φ.2)
            right_inv := fun ψ => by
              change s ≫ E.proj ≫ ψ = ψ
              rw [← Category.assoc, hs, Category.id_comp] }, fun _ => rfl⟩
  rw [hV]
  refine Eq.trans ?_ (whiskerLeft_snd _ _).symm
  rw [← Category.assoc, E.smul_proj, Category.assoc]

/-- `Aut(E, φ)` is the stabiliser of `φ` among the automorphisms of the torsor over `𝟙_T`: an
automorphism `u` of `E` in `Bun_𝒢` over `𝟙_T` underlies an element of `Aut(E, φ)` iff
`φ ∘ u = φ` (so for `GL₁`, `φ = t`, the scalar `-1` lies in `Aut(E, φ)`, while a torsor
automorphism moving `φ` does not).
Catalogue: nt-con-automorphism-group-scheme-of-a-higgs-bundle. -/
theorem HitchinModuli.exists_mem_aut_iff (E : HitchinModuli p 𝒢 𝔤D) (u : E.toBun ≅ E.toBun)
    (hu : Bun.Hom.base u.hom = 𝟙 _) :
    (∃ h ∈ E.aut, HitchinModuli.forget.mapIso h = u) ↔
      Bun.Hom.tot u.hom ≫ E.field = E.field := by
  constructor
  · rintro ⟨h, -, rfl⟩
    exact h.hom.comm
  · intro hφ
    have hu' : Bun.Hom.tot u.inv ≫ Bun.Hom.tot u.hom = 𝟙 _ :=
      congrArg (fun f => Bun.Hom.tot f) u.inv_hom_id
    have hinv : Bun.Hom.tot u.inv ≫ E.field = E.field := by
      conv_lhs => rw [← hφ]
      rw [← Category.assoc, hu', Category.id_comp]
    refine ⟨⟨⟨u.hom, hφ⟩, ⟨u.inv, hinv⟩, HitchinModuli.Hom.ext u.hom_inv_id,
      HitchinModuli.Hom.ext u.inv_hom_id⟩, (HitchinModuli.mem_aut_iff E _).2 hu, ?_⟩
    exact Iso.ext rfl

end HitchinModuli

/-- `A(T)` is a point for `T = ∅`, whatever `𝔠_D` (even with no section over `X`).
Catalogue: nt-def-hitchin-base. -/
theorem hitchinBase_nonempty_of_isEmpty (𝔠D : Over X) (T : Over S) [IsEmpty T.left] :
    Nonempty ((hitchinBase p 𝔠D).obj (op T)) := by
  have : IsEmpty ((Over.pullback p).obj T).left :=
    ⟨fun z => IsEmpty.false ((pullback.fst T.hom p) z)⟩
  show Nonempty ((Over.pullback p).obj T ⟶ 𝔠D)
  exact ⟨Over.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _)⟩

/-- For `𝔠_D = X` (a group with trivial invariants) `A(T)` has at most one point.
Catalogue: nt-def-hitchin-base. -/
theorem hitchinBase_subsingleton (𝔠D : Over X) [IsIso 𝔠D.hom] (T : Over S) :
    Subsingleton ((hitchinBase p 𝔠D).obj (op T)) := by
  show Subsingleton ((Over.pullback p).obj T ⟶ 𝔠D)
  exact ⟨fun a b => Over.OverMorphism.ext (by rw [← cancel_mono 𝔠D.hom, Over.w a, Over.w b])⟩

/-- The case of `GL_r` at `D = 0`, for every `r` and every `X → S`: for `𝔠_D = 𝔸^r_X` the
Hitchin base is `A(T) ≃ H⁰(X ×_S T, 𝒪)^r` (the `r` coefficients of the characteristic
polynomial), via Mathlib's `AffineSpace.homOverEquiv`.
Catalogue: nt-def-hitchin-base. -/
theorem nonempty_hitchinBase_affineSpace_equiv (r : ℕ) (T : Over S) :
    Nonempty ((hitchinBase p ((𝔸(ULift.{u} (Fin r); X)).asOver X)).obj (op T) ≃
      (ULift.{u} (Fin r) → Γ(((Over.pullback p).obj T).left, ⊤))) := by
  let _ : ((Over.pullback p).obj T).left.Over X := ⟨((Over.pullback p).obj T).hom⟩
  refine ⟨Equiv.trans ?_ (AffineSpace.homOverEquiv X)⟩
  exact
    { toFun a := ⟨a.left, ⟨Over.w a⟩⟩
      invFun f := Over.homMk f.1 f.2.comp_over
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The Hitchin map is a function: a Higgs bundle has at most one Hitchin image.
Catalogue: nt-def-hitchin-base. -/
theorem IsHitchinImage.unique {𝔤D 𝔠D Y : Over X} [ModObj 𝒢 𝔤D] (χ : 𝔤D ⟶ 𝔠D)
    (hχ : ModObj.smul (M := 𝒢) (X := 𝔤D) ≫ χ = snd 𝒢 𝔤D ≫ χ) (E : Scheme.Torsor 𝒢 Y)
    (φ : E.tot ⟶ 𝔤D) {a a' : Y ⟶ 𝔠D} (ha : IsHitchinImage χ hχ E φ a)
    (ha' : IsHitchinImage χ hχ E φ a') : a = a' := by
  have := E.flat
  have := E.surjective
  have : Epi E.proj.left := Flat.epi_of_flat_of_surjective _
  have : Epi E.proj := Over.epi_of_epi_left _
  exact (cancel_epi E.proj).1 ((show E.proj ≫ a = φ ≫ χ from ha).trans
    (show E.proj ≫ a' = φ ≫ χ from ha').symm)

/-- `f ∘ σ = id`: the Hitchin image of `σ(a)` is `a` and only `a`.
Catalogue: nt-con-hitchin-section. -/
theorem HitchinSection.isHitchinImage_iff {𝔤D 𝔠D : Over X} [ModObj 𝒢 𝔤D] {χ : 𝔤D ⟶ 𝔠D}
    {hχ : ModObj.smul (M := 𝒢) (X := 𝔤D) ≫ χ = snd 𝒢 𝔤D ≫ χ} (σ : HitchinSection p 𝒢 χ hχ)
    (T : Over S) (a a' : (Over.pullback p).obj T ⟶ 𝔠D) :
    IsHitchinImage χ hχ (σ.torsor T a) (σ.field T a) a' ↔ a' = a :=
  ⟨fun h => IsHitchinImage.unique 𝒢 χ hχ _ _ h (σ.isHitchinImage T a),
    fun h => h ▸ σ.isHitchinImage T a⟩

/-- No Hitchin section when `𝔤_D = ∅` and `A(T)` has a point over a nonempty `X ×_S T`.
Catalogue: nt-con-hitchin-section. -/
theorem HitchinSection.isEmpty {𝔤D 𝔠D : Over X} [ModObj 𝒢 𝔤D] (χ : 𝔤D ⟶ 𝔠D)
    (hχ : ModObj.smul (M := 𝒢) (X := 𝔤D) ≫ χ = snd 𝒢 𝔤D ≫ χ) [IsEmpty 𝔤D.left]
    (T : Over S) (a : (Over.pullback p).obj T ⟶ 𝔠D) (y : ((Over.pullback p).obj T).left) :
    IsEmpty (HitchinSection p 𝒢 χ hχ) := by
  refine ⟨fun σ => ?_⟩
  obtain ⟨e, -⟩ := (σ.torsor T a).surjective.surj y
  exact IsEmpty.false ((σ.field T a).left e)

/-- For `r = 2` the spectral polynomial is `t² - a₁ t + a₂`.
Catalogue: nt-con-spectral-curve. -/
theorem spectralPolynomial_two (R : Type u) [CommRing R] :
    spectralPolynomial 2 R = Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X 0) * Polynomial.X +
      Polynomial.C (MvPolynomial.X 1) := by
  simp only [spectralPolynomial, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.isValue,
    Nat.reduceAdd, Nat.reduceSub, pow_one, pow_zero, map_mul, map_neg, map_one, mul_one,
    neg_one_sq, one_mul]
  ring

/-- The spectral polynomial is monic of degree `r`, so the spectral cover is finite flat of
degree `r`.
Catalogue: nt-con-spectral-curve. -/
theorem spectralPolynomial_monic (r : ℕ) (R : Type u) [CommRing R] :
    (spectralPolynomial r R).Monic := by
  refine Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt ?_)
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe r)).2 fun i _ => ?_
  refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact WithBot.coe_lt_coe.2 (show r - 1 - i.1 < r by have := i.2; omega)

/-- For `GL_0` the universal spectral cover is empty (`t⁰ = 1` has no zeros).
Catalogue: nt-con-spectral-curve. -/
theorem isEmpty_universalSpectralCover_zero (R : Type u) [CommRing R] :
    IsEmpty (Spec (.of (AdjoinRoot (spectralPolynomial 0 R)))) := by
  have h : (1 : Polynomial (MvPolynomial (Fin 0) R)) = spectralPolynomial 0 R := by
    simp only [spectralPolynomial, pow_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have h01 : (1 : AdjoinRoot (spectralPolynomial 0 R)) = 0 := by
    rw [← map_one (AdjoinRoot.mk (spectralPolynomial 0 R))]
    exact (congrArg (AdjoinRoot.mk _) h).trans AdjoinRoot.mk_self
  have : Subsingleton (AdjoinRoot (spectralPolynomial 0 R)) :=
    subsingleton_of_zero_eq_one h01.symm
  exact inferInstanceAs (IsEmpty (PrimeSpectrum (AdjoinRoot (spectralPolynomial 0 R))))

/-- If `a` lifts through `π : 𝔱_D → 𝔠_D`, the cameral cover `X̃_a → X ×_S T` has a section.
Catalogue: nt-con-cameral-cover-2. -/
theorem hitchinCameralCover_exists_section {W : Type*} [Group W] (𝔱D : Action (Over X) W)
    {𝔠D : Over X} (π : 𝔱D.V ⟶ 𝔠D) (hπ : ∀ w, 𝔱D.ρ w ≫ π = π) {T : Over S}
    (a : (Over.pullback p).obj T ⟶ 𝔠D) (b : (Over.pullback p).obj T ⟶ 𝔱D.V) (h : b ≫ π = a) :
    ∃ s, s ≫ (hitchinCameralCover p 𝔱D π hπ a).V.hom = 𝟙 _ :=
  ⟨pullback.lift (𝟙 _) b.left (by rw [Category.id_comp, ← h, Over.comp_left]),
    pullback.lift_fst _ _ _⟩

/-- If `π : 𝔱_D → 𝔠_D` is an isomorphism (`W` trivial), so is every cameral cover.
Catalogue: nt-con-cameral-cover-2. -/
theorem isIso_hitchinCameralCover_hom {W : Type*} [Group W] (𝔱D : Action (Over X) W)
    {𝔠D : Over X} (π : 𝔱D.V ⟶ 𝔠D) (hπ : ∀ w, 𝔱D.ρ w ≫ π = π) [IsIso π] {T : Over S}
    (a : (Over.pullback p).obj T ⟶ 𝔠D) : IsIso (hitchinCameralCover p 𝔱D π hπ a).V.hom := by
  have : IsIso π.left := Functor.map_isIso (Over.forget X) π
  dsimp only [hitchinCameralCover, Scheme.cameralCover, Over.mk_hom]
  infer_instance

/-- The induced `W`-action on the cameral cover moves the `𝔱_D` coordinate by `w`:
`pr₂ (w · (y, x)) = w · x` on `X̃_a = (X ×_S T) ×_{𝔠_D} 𝔱_D` (so it is trivial only when the action
on `𝔱_D` is).
Catalogue: nt-con-cameral-cover-2. -/
theorem hitchinCameralCover_ρ_snd {W : Type*} [Group W] (𝔱D : Action (Over X) W)
    {𝔠D : Over X} (π : 𝔱D.V ⟶ 𝔠D) (hπ : ∀ w, 𝔱D.ρ w ≫ π = π) {T : Over S}
    (a : (Over.pullback p).obj T ⟶ 𝔠D) (w : W) :
    ((hitchinCameralCover p 𝔱D π hπ a).ρ w).left ≫ pullback.snd a.left π.left =
      pullback.snd a.left π.left ≫ (𝔱D.ρ w).left :=
  pullback.lift_snd _ _ _

/-- When `X = {v}`, the open `(X - v) ×_S T` of `X ×_S T` is empty. (Helper.) -/
theorem isEmpty_preimage_compl {Y : Scheme.{u}} (f : Y ⟶ X) {v : X} (hv : IsClosed {v})
    (hX : ∀ x : X, x = v) : IsEmpty (f ⁻¹ᵁ (⟨{v}ᶜ, hv.isOpen_compl⟩ : X.Opens)).toScheme := by
  refine ⟨fun y => ?_⟩
  have hy : (f ⁻¹ᵁ (⟨{v}ᶜ, hv.isOpen_compl⟩ : X.Opens)).ι y ∈
      ((f ⁻¹ᵁ (⟨{v}ᶜ, hv.isOpen_compl⟩ : X.Opens) : Y.Opens) : Set Y) :=
    (Scheme.Opens.range_ι _) ▸ Set.mem_range_self y
  change _ ∈ ({v} : Set X)ᶜ at hy
  exact hy (hX _)

/-- When `X = {v}`, `ζ : G_v → Bun_𝒢` is surjective (every torsor is trivial on `∅`).
Catalogue: nt-con-gluing-morphism-gv-bung. -/
theorem Bun.gluing_surjective_of_forall_eq {v : X} (hv : IsClosed {v}) (hX : ∀ x : X, x = v) :
    Function.Surjective (Bun.gluing p 𝒢 v hv).obj := fun E => by
  have := isEmpty_preimage_compl ((Over.pullback p).obj E.base).hom hv hX
  exact ⟨⟨E, isInitialOfIsEmpty.to _, isInitialOfIsEmpty.hom_ext _ _⟩, rfl⟩

/-- When `X = {v}`, `ζ : G_v → Bun_𝒢` is injective (the trivialisation on `∅` is unique).
Catalogue: nt-con-gluing-morphism-gv-bung. -/
theorem Bun.gluing_injective_of_forall_eq {v : X} (hv : IsClosed {v}) (hX : ∀ x : X, x = v) :
    Function.Injective (Bun.gluing p 𝒢 v hv).obj := by
  rintro ⟨E, s, hs⟩ ⟨E', s', hs'⟩ h
  change E = E' at h
  subst h
  have := isEmpty_preimage_compl ((Over.pullback p).obj E.base).hom hv hX
  obtain rfl : s = s' := isInitialOfIsEmpty.hom_ext _ _
  rfl

end AlgebraicGeometry
