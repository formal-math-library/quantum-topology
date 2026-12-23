/-
Pullbacks and direct images along a section.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Comorphism
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Localizing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackFree
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackTot
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SectionPairing

/-!
# Pullbacks and direct images along a section

Let `ρ` be an affine morphism `A ⟶ W` and `p : W ⟶ A` a morphism with `ρ` as a section.  Then
pullback along `p` maps to the direct image along `ρ`, and a function on `A` times a pulled back
section pairs the direct image of the structure sheaf with the pullback into the direct image.  On
a coherent sheaf this makes the direct image the tensor product over the functions on every open.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Comorphism.IsSectionOf`
* `AlgebraicGeometry.GradedRingDiagram.Comorphism.IsSectionOf.pullToImage`
* `AlgebraicGeometry.GradedRingDiagram.Comorphism.IsSectionOf.bijective_lift_imagePairing`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule LaurentCoaction
open DirectSum TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {W : GradedRingDiagram P}
  {A : GradedRingDiagram Q}

/-- The pulled back sections generate the sums of weights of a pullback. -/
theorem span_range_pullTot (p : Map W A) (M : A.Modules) (U : P) :
    Submodule.span (W.ring U) (Set.range (pullTot p M U)) = ⊤ := by
  classical
  let S := Submodule.span (W.ring U) (Set.range (pullTot p M U))
  suffices h : ∀ z, z ∈ S from eq_top_iff.2 fun z _ => h z
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add z z' hz hz' => exact add_mem hz hz' 
  | of e t =>
    show totOf (pullModule p M) U e t ∈ S
    obtain ⟨w, rfl⟩ := tensorProj_app_surjective (k := ℂ) p.bimodule (M := M)
      (B := (⟨U, e⟩ : W.Site)) t
    let L := totOf (pullModule p M) U e ∘ₗ
      ((valueAt ℂ (⟨U, e⟩ : W.Site)).map ((tensorProj p.bimodule).app M)).hom
    show L w ∈ S
    induction w using DirectSum.induction_on with
    | zero => exact (map_zero L).symm ▸ zero_mem S
    | add w w' hw hw' => exact (map_add L w w').symm ▸ add_mem hw hw'
    | of A' u =>
      let L' := L ∘ₗ incl (fun A => p.bimodule.obj (Opposite.op A)) M A' (⟨U, e⟩ : W.Site)
      show L' u ∈ S
      induction u using TensorProduct.induction_on with
      | zero => exact (map_zero L').symm ▸ zero_mem S
      | add u u' hu hu' => exact (map_add L' u u').symm ▸ add_mem hu hu'
      | tmul x y =>
        change p.homTo A' (⟨U, e⟩ : W.Site) at y
        by_cases h : A'.pos ≤ p.base U
        · show totOf (pullModule p M) U e (tensorMk p.bimodule M A' _ (x ⊗ₜ y)) ∈ S
          rw [← smul_pullTot_totRes p M h y x]
          exact S.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
        · obtain rfl : y = 0 := Subtype.ext (y.2.2 h)
          exact ((congrArg L' (TensorProduct.tmul_zero _ x)).trans (map_zero L')).symm ▸ zero_mem S

/-- The functions of a morphism with free functions are flat. -/
theorem flat_app_of_hasFreeFunctions (p : Map W A) [p.HasFreeFunctions] (U : P) :
    (p.app U).toRingHom.Flat := by
  obtain ⟨ι, -, u, -, hu⟩ := Map.HasFreeFunctions.exists_basis (φ := p) U
  let : Algebra (A.ring (p.base U)) (W.ring U) := (p.app U).toRingHom.toAlgebra
  show Module.Flat (A.ring (p.base U)) (W.ring U)
  let e : (ι →₀ A.ring (p.base U)) →ₗ[A.ring (p.base U)] W.ring U :=
    Finsupp.linearCombination _ u
  have he : (e : (ι →₀ A.ring (p.base U)) → W.ring U) = p.freeSum u := funext fun c => by
    induction c using Finsupp.induction_linear with
    | zero => exact (map_zero e).trans (map_zero (p.freeSum u)).symm
    | add c c' hc hc' =>
      exact (map_add e c c').trans
        ((congrArg₂ (· + ·) hc hc').trans (map_add (p.freeSum u) c c').symm)
    | single i a =>
      refine (Finsupp.linearCombination_single _ a i).trans ?_
      exact (p.freeSum_single u i a).symm
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective e (he ▸ hu)).symm

namespace Comorphism

variable {ρ : Comorphism W A} {p : Map W A}

/-- `ρ` is a section of `p`: on every open the composite of the functions is the restriction. -/
structure IsSectionOf (ρ : Comorphism W A) (p : Map W A) : Prop where
  base_le : ∀ U, p.base U ≤ ρ.base U
  app_app : ∀ U f, ρ.app U (p.app U f) = A.res (base_le U) f

namespace IsSectionOf

variable (hρ : ρ.IsSectionOf p)

/-- A function of the bimodule of `p` as a morphism of opens and weights of `A`. -/
def toHom (A' : A.Site) (B : W.Site) :
    p.homTo A' B →ₗ[ℂ] (A' ⟶ ρ.siteFunctor.obj B) where
  toFun y := ⟨ρ.app B.pos y.1, ρ.app_mem_piece y.2.1, fun h => by
    rw [y.2.2 fun h' => h (h'.trans (hρ.base_le B.pos)), map_zero]
    rfl⟩
  map_add' y y' := Subtype.ext (map_add (ρ.app B.pos) y.1 y'.1)
  map_smul' c y := Subtype.ext (map_smul (ρ.app B.pos) c y.1)

theorem toHom_resMul (A' : A.Site) {B B' : W.Site} (g : B ⟶ B') (y : p.homTo A' B) :
    hρ.toHom A' B' ⟨Map.resMul g y.1, p.resMul_mem g y.2⟩ =
      hρ.toHom A' B y ≫ ρ.siteFunctor.map g := by
  refine Subtype.ext ?_
  show ρ.app B'.pos (Map.resMul g y.1) =
    Site.compVal (X := A) A' (B := ⟨ρ.base B.pos, B.wt⟩) (D := ⟨ρ.base B'.pos, B'.wt⟩)
      (ρ.app B.pos y.1) (ρ.app B'.pos g.1)
  by_cases h : B.pos ≤ B'.pos
  · rw [Map.resMul_apply g h, map_mul, ← ρ.natural h]
    exact (Site.compVal_eq (X := A) (A := A') (B := ⟨ρ.base B.pos, B.wt⟩)
      (D := ⟨ρ.base B'.pos, B'.wt⟩) (hρ.toHom A' B y).2.2 _ (ρ.base_monotone h)).symm
  · rw [show g = 0 from Subtype.ext (g.2.2 h)]
    show ρ.app B'.pos (Map.resMul (0 : B ⟶ B') y.1) =
      Site.compVal (X := A) A' (B := ⟨ρ.base B.pos, B.wt⟩) (D := ⟨ρ.base B'.pos, B'.wt⟩)
        (ρ.app B.pos y.1) (ρ.app B'.pos 0)
    simp [Map.resMul, h, Site.compVal]

theorem toHom_pullFun {A'' A' : A.Site} (f : A'' ⟶ A') (B : W.Site) (y : p.homTo A' B) :
    hρ.toHom A'' B ⟨p.pullFun f B.pos * y.1, p.pullFun_mul_mem f y.2⟩ =
      f ≫ hρ.toHom A' B y := by
  refine Subtype.ext ?_
  show ρ.app B.pos (p.pullFun f B.pos * y.1) =
    Site.compVal (X := A) A'' (D := ⟨ρ.base B.pos, B.wt⟩) f.1 (ρ.app B.pos y.1)
  by_cases h : A'.pos ≤ p.base B.pos
  · rw [p.pullFun_of_le f h, map_mul, hρ.app_app, A.res_trans,
      Site.compVal_eq f.2.2 _ (h.trans (hρ.base_le B.pos))]
  · rw [y.2.2 h, mul_zero, map_zero]
    simp [Site.compVal]

/-- A section and a function of the bimodule, as a section of the direct image. -/
def imageValue (M : A.Modules) (A' : A.Site) (B : W.Site) :
    M.obj.obj A' →ₗ[ℂ] p.homTo A' B →ₗ[ℂ] (ρ.directImage.obj M).obj.obj B :=
  LinearMap.mk₂ ℂ (fun x y => M.obj.map (hρ.toHom A' B y) x)
    (fun _ _ _ => map_add _ _ _) (fun c _ _ => map_smul _ c _)
    (fun x y y' => by
      rw [map_add, show hρ.toHom A' B y + hρ.toHom A' B y' =
        (1 : ℂ) • hρ.toHom A' B y + hρ.toHom A' B y' by rw [one_smul], M.property]
      simp
      rfl)
    fun c x y => by
      rw [map_smul, show c • hρ.toHom A' B y = c • hρ.toHom A' B y + 0 from (add_zero _).symm,
        M.property, M.obj.map_zero]
      simp
      rfl

/-- The pairing giving the map from the pullback to the direct image. -/
def imageValuePairing (M : A.Modules) : Pairing p.bimodule M (ρ.directImage.obj M) where
  app := hρ.imageValue M
  naturality A' {B B'} g x y := by
    change p.homTo A' B at y
    show M.obj.map (hρ.toHom A' B' ⟨Map.resMul g y.1, _⟩) x =
      M.obj.map (ρ.siteFunctor.map g) (M.obj.map (hρ.toHom A' B y) x)
    rw [hρ.toHom_resMul A' g y, M.obj.map_comp]
    rfl
  balanced {A'' A'} f B x y := by
    change p.homTo A' B at y
    show M.obj.map (hρ.toHom A' B y) (M.obj.map f x) =
      M.obj.map (hρ.toHom A'' B ⟨p.pullFun f B.pos * y.1, _⟩) x
    rw [hρ.toHom_pullFun f B y, M.obj.map_comp]
    rfl

/-- **The map from the pullback along `p` to the direct image along its section.** -/
def pullToImage : tensorWith p.bimodule ⟶ ρ.directImage where
  app M := (hρ.imageValuePairing M).descTensor
  naturality M N χ := (hρ.imageValuePairing M).map_comp_descTensor (hρ.imageValuePairing N) χ
    (ρ.directImage.map χ) fun A' B x y => (app_map χ (hρ.toHom A' B y) x).symm

theorem pullToImage_tensorMk (M : A.Modules) (A' : A.Site) (B : W.Site) (x : M.obj.obj A')
    (y : p.homTo A' B) :
    (hρ.pullToImage.app M).hom.app B (tensorMk p.bimodule M A' B (x ⊗ₜ y)) =
      M.obj.map (hρ.toHom A' B y) x :=
  congr($((hρ.imageValuePairing M).tensorProj_descTensor).hom.app B
    (incl (fun A => p.bimodule.obj (Opposite.op A)) M A' B (x ⊗ₜ y))).trans
      ((hρ.imageValuePairing M).descAt_incl A' B x y)

/-- A pulled back section maps to its restriction. -/
theorem totEquiv_totMap_pullToImage (M : A.Modules) (U : P) (z : Tot M (p.base U)) :
    ρ.totEquiv M U (totMap U (hρ.pullToImage.app M) (pullTot p M U z)) =
      totRes M (hρ.base_le U) z := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | of e x =>
    show ρ.totEquiv M U (totMapLin U (hρ.pullToImage.app M) (pullTot p M U (totOf M _ e x))) =
      totRes M (hρ.base_le U) (totOf M _ e x)
    refine ((congrArg (fun w => ρ.totEquiv M U (totMapLin U (hρ.pullToImage.app M) w))
      (pullTot_totOf p M U e x)).trans ((congrArg (ρ.totEquiv M U)
        ((totMapLin_totOf _ e _).trans (congrArg (totOf (ρ.directImage.obj M) U e)
          (hρ.pullToImage_tensorMk M _ _ x _)))).trans (totEquiv_totOf ρ e _))).trans ?_
    refine Eq.trans ?_ (DirectSum.toModule_lof ℂ
      (M := fun d : ℤ => M.obj.obj (⟨p.base U, d⟩ : A.Site)) e x).symm
    refine congrArg (totOf M (ρ.base U) e) (congrArg (fun g => M.obj.map g x) (Subtype.ext ?_))
    show ρ.app U (BarOpen.one p U e).1 = (homComponent (hρ.base_le U) e e (1 : A.ring _)).1
    rw [homComponent_coe (hρ.base_le U) (by rw [sub_self]; exact one_mem_piece _)]
    exact map_one (ρ.app U)

/-- The function of a sum of sections of the direct image of the structure sheaf. -/
abbrev imageUnitValue (U : P) :
    Tot (ρ.directImage.obj (unitSheaf A)) U →ₗ[ℂ] A.ring (ρ.base U) :=
  totUnitValue (ρ.base U) ∘ₗ (ρ.totEquiv (unitSheaf A) U).toLinearMap

theorem imageUnitValue_smul (U : P) (f : W.ring U)
    (a : Tot (ρ.directImage.obj (unitSheaf A)) U) :
    imageUnitValue (ρ := ρ) U (f • a) = ρ.app U f * imageUnitValue U a :=
  (congrArg (totUnitValue (ρ.base U)) (ρ.totEquiv_smul f a)).trans (totUnitValue_smul _ _ _)

/-- A function times the image of a section. -/
def imageBilin {N : W.Modules} {M : A.Modules} (ψ : N ⟶ ρ.directImage.obj M) (U : P) :
    Tot (ρ.directImage.obj (unitSheaf A)) U →ₗ[W.ring U]
      Tot N U →ₗ[W.ring U] Tot (ρ.directImage.obj M) U :=
  LinearMap.mk₂ (W.ring U)
    (fun a z => (ρ.totEquiv M U).symm (imageUnitValue U a • ρ.totEquiv M U (totMap U ψ z)))
    (fun a a' z => by simp only [map_add, add_smul])
    (fun f a z => (ρ.totEquiv M U).injective (by
      rw [totEquiv_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        imageUnitValue_smul, mul_smul]))
    (fun a z z' => by simp only [map_add, smul_add])
    fun f a z => (ρ.totEquiv M U).injective (by
      rw [totEquiv_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        map_smul (totMap U ψ), totEquiv_smul, smul_comm])

theorem totEquiv_imageBilin {N : W.Modules} {M : A.Modules} (ψ : N ⟶ ρ.directImage.obj M) (U : P)
    (a : Tot (ρ.directImage.obj (unitSheaf A)) U) (z : Tot N U) :
    ρ.totEquiv M U (imageBilin ψ U a z) =
      imageUnitValue U a • ρ.totEquiv M U (totMap U ψ z) :=
  (ρ.totEquiv M U).apply_symm_apply _

/-- **The pairing of the direct image of the structure sheaf with a sheaf over a direct image.** -/
def imagePairing {N : W.Modules} {M : A.Modules} (ψ : N ⟶ ρ.directImage.obj M) :
    SectionPairing (ρ.directImage.obj (unitSheaf A)) N (ρ.directImage.obj M) where
  bilin := imageBilin ψ
  res {U V} h a z := (ρ.totEquiv M V).injective <| by
    rw [totEquiv_totRes, totEquiv_imageBilin, totEquiv_imageBilin, LinearMap.map_smulₛₗ]
    refine congrArg₂ (· • ·) ?_ ?_
    · exact (totUnitValue_totRes _ _).symm.trans
        (congrArg (totUnitValue _) (totEquiv_totRes ρ h a).symm)
    · rw [totRes_totMap, totEquiv_totRes]
  weight U i j x y := ⟨M.obj.map (Site.homMk le_rfl
      (show unitValue (⟨ρ.base U, i⟩ : A.Site) x ∈ A.piece (ρ.base U) (i + j - j) by
        rw [add_sub_cancel_right]
        exact unitValue_mem _ x) : (⟨ρ.base U, j⟩ : A.Site) ⟶ ⟨ρ.base U, i + j⟩)
      (ψ.hom.app _ y), (ρ.totEquiv M U).injective <| by
    refine (totEquiv_imageBilin ψ U _ _).trans (Eq.trans ?_ (totEquiv_totOf ρ (i + j) _).symm)
    show totUnitValue (ρ.base U) (totOf (unitSheaf A) (ρ.base U) i x) •
      ρ.totEquiv M U (totMapLin U ψ (totOf N U j y)) = _
    refine ((congrArg₂ (· • ·) (totUnitValue_totOf (ρ.base U) i x)
      ((congrArg (ρ.totEquiv M U) (totMapLin_totOf ψ j y)).trans
        (totEquiv_totOf ρ j _))).trans ?_)
    exact smul_totOf (show j + i = i + j by ring) (unitValue_mem _ x) _⟩

/-- The direct image of the structure sheaf has the functions as its sums of weights. -/
def imageUnitEquiv (U : P) :
    Tot (ρ.directImage.obj (unitSheaf A)) U ≃ₗ[ℂ] A.ring (ρ.base U) :=
  (ρ.totEquiv (unitSheaf A) U).trans ((totUnitEquiv (ρ.base U)).restrictScalars ℂ)

/-- A function on the preimage as an endomorphism of the direct image of the structure sheaf. -/
def imageScalar (U : P) (c : A.ring (ρ.base U)) :
    Tot (ρ.directImage.obj (unitSheaf A)) U →ₗ[W.ring U]
      Tot (ρ.directImage.obj (unitSheaf A)) U where
  toFun a := (imageUnitEquiv U).symm (c * imageUnitValue U a)
  map_add' a a' := by rw [map_add, mul_add, map_add]
  map_smul' f a := (imageUnitEquiv U).injective <| by
    refine ((imageUnitEquiv U).apply_symm_apply _).trans ?_
    refine Eq.trans ?_ (imageUnitValue_smul U f _).symm
    rw [imageUnitValue_smul,
      show imageUnitValue U ((imageUnitEquiv U).symm (c * imageUnitValue U a)) =
        c * imageUnitValue U a from (imageUnitEquiv U).apply_symm_apply _]
    exact mul_left_comm _ _ _

theorem imageUnitValue_imageScalar (U : P) (c : A.ring (ρ.base U))
    (a : Tot (ρ.directImage.obj (unitSheaf A)) U) :
    imageUnitValue U (imageScalar U c a) = c * imageUnitValue U a :=
  (imageUnitEquiv U).apply_symm_apply _

/-- A pulled back function times a pulled back section is the pulled back multiple. -/
theorem smul_tmul_pullTot {U : P} {M : A.Modules}
    (a : Tot (ρ.directImage.obj (unitSheaf A)) U) (f : A.ring (p.base U)) (x : Tot M (p.base U)) :
    p.app U f • (a ⊗ₜ[W.ring U] pullTot p M U x) = a ⊗ₜ[W.ring U] pullTot p M U (f • x) := by
  rw [← TensorProduct.tmul_smul, ← pullTot_smul]

/-- **On a coherent sheaf the direct image is the tensor product on every open.** -/
theorem bijective_lift_imagePairing [IsLocalizing A] {M : A.Modules} (hM : IsCoherent M) (U : P) :
    Function.Bijective
      (TensorProduct.lift ((imagePairing (hρ.pullToImage.app M)).bilin U)) := by
  obtain ⟨g, hg⟩ := (inferInstance : IsLocalizing A).exists_away (hρ.base_le U)
  have hloc := hM.isLocalizedModule_totRes (hρ.base_le U) g hg
  let : Algebra (A.ring (p.base U)) (A.ring (ρ.base U)) :=
    (A.res (hρ.base_le U)).toRingHom.toAlgebra
  let one : Tot (ρ.directImage.obj (unitSheaf A)) U := (imageUnitEquiv U).symm 1
  have hone : imageUnitValue U one = 1 := (imageUnitEquiv U).apply_symm_apply 1
  let L := TensorProduct.lift ((imagePairing (hρ.pullToImage.app M)).bilin U)
  have hL (a : Tot (ρ.directImage.obj (unitSheaf A)) U) (x : Tot M (p.base U)) :
      ρ.totEquiv M U (L (a ⊗ₜ pullTot p M U x)) =
        imageUnitValue U a • totRes M (hρ.base_le U) x := by
    show ρ.totEquiv M U (imageBilin (hρ.pullToImage.app M) U a (pullTot p M U x)) = _
    rw [totEquiv_imageBilin, hρ.totEquiv_totMap_pullToImage]
  -- Every tensor becomes a pulled back section on multiplying with a power of `g`.
  have key (t : Tot (ρ.directImage.obj (unitSheaf A)) U ⊗[W.ring U] Tot (pullModule p M) U) :
      ∃ (n : ℕ) (x : Tot M (p.base U)),
        p.app U (g ^ n) • t = one ⊗ₜ pullTot p M U x := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by rw [smul_zero, map_zero, TensorProduct.tmul_zero]⟩
    | add t t' ht ht' =>
      obtain ⟨n, x, hx⟩ := ht
      obtain ⟨n', x', hx'⟩ := ht'
      refine ⟨n + n', g ^ n' • x + g ^ n • x', ?_⟩
      rw [pow_add, map_mul, smul_add, map_add, TensorProduct.tmul_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [mul_comm, mul_smul, hx, smul_tmul_pullTot]
      · rw [mul_smul, hx', smul_tmul_pullTot]
    | tmul a z =>
      induction span_range_pullTot p M U ▸ Submodule.mem_top (x := z) using
        Submodule.span_induction generalizing a with
      | zero => exact ⟨0, 0, by rw [TensorProduct.tmul_zero, smul_zero, map_zero,
          TensorProduct.tmul_zero]⟩
      | add z z' _ _ hz hz' =>
        obtain ⟨n, x, hx⟩ := hz a
        obtain ⟨n', x', hx'⟩ := hz' a
        refine ⟨n + n', g ^ n' • x + g ^ n • x', ?_⟩
        rw [pow_add, map_mul, TensorProduct.tmul_add, smul_add, map_add, TensorProduct.tmul_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [mul_comm, mul_smul, hx, smul_tmul_pullTot]
        · rw [mul_smul, hx', smul_tmul_pullTot]
      | smul f z _ hz =>
        rw [← TensorProduct.smul_tmul]
        exact hz (f • a)
      | mem z hz =>
        obtain ⟨x, rfl⟩ := hz
        obtain ⟨⟨c, ⟨_, n, rfl⟩⟩, hc⟩ :=
          IsLocalization.surj (M := Submonoid.powers g) (imageUnitValue U a)
        refine ⟨n, c • x, ?_⟩
        rw [← smul_tmul_pullTot, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        refine congrArg (· ⊗ₜ[W.ring U] pullTot p M U x) ((imageUnitEquiv U).injective ?_)
        show imageUnitValue U (p.app U (g ^ n) • a) = imageUnitValue U (p.app U c • one)
        rw [imageUnitValue_smul, imageUnitValue_smul, hone, mul_one, hρ.app_app, hρ.app_app,
          mul_comm]
        exact hc
  refine ⟨(injective_iff_map_eq_zero L).2 fun t ht => ?_, fun y => ?_⟩
  · obtain ⟨n, x, hx⟩ := key t
    have h0 : totRes M (hρ.base_le U) x = 0 := by
      have h := hL one x
      rw [← hx, map_smul, ht, smul_zero, map_zero, hone, one_smul] at h
      exact h.symm
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers g)
      (f := (totResHom M (hρ.base_le U)).hom) (x₁ := x) (x₂ := 0) (h0.trans (map_zero _).symm)
    have hm' : g ^ m • x = 0 := hm.trans (smul_zero _)
    have h : p.app U (g ^ (m + n)) • t = 0 := by
      rw [pow_add, map_mul, mul_smul, hx, smul_tmul_pullTot, hm', map_zero,
        TensorProduct.tmul_zero]
    obtain ⟨u, hu⟩ := IsLocalization.map_units (A.ring (ρ.base U))
      (⟨g ^ (m + n), m + n, rfl⟩ : Submonoid.powers g)
    let v := imageScalar (ρ := ρ) U (u⁻¹ : (A.ring (ρ.base U))ˣ).1
    have hv (a : Tot (ρ.directImage.obj (unitSheaf A)) U) : v (p.app U (g ^ (m + n)) • a) = a :=
      (imageUnitEquiv U).injective <| by
        show imageUnitValue U (v (p.app U (g ^ (m + n)) • a)) = imageUnitValue U a
        rw [imageUnitValue_imageScalar, imageUnitValue_smul, hρ.app_app]
        exact (congrArg (fun w => (u⁻¹ : (A.ring (ρ.base U))ˣ).1 * (w * imageUnitValue U a))
          hu.symm).trans (u.inv_mul_cancel_left _)
    have hvt : LinearMap.rTensor _ v (p.app U (g ^ (m + n)) • t) = t := by
      refine LinearMap.congr_fun (f := LinearMap.rTensor (Tot (pullModule p M) U) v ∘ₗ
        LinearMap.lsmul _ _ (p.app U (g ^ (m + n)))) (g := LinearMap.id) ?_ t
      refine TensorProduct.ext' fun a z => ?_
      show LinearMap.rTensor _ v (p.app U (g ^ (m + n)) • (a ⊗ₜ[W.ring U] z)) = a ⊗ₜ z
      rw [TensorProduct.smul_tmul']
      exact (LinearMap.rTensor_tmul _ _ _ _).trans (congrArg (· ⊗ₜ[W.ring U] z) (hv a))
    rw [← hvt, h, map_zero]
  · obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers g)
      (totResHom M (hρ.base_le U)).hom (ρ.totEquiv M U y)
    obtain ⟨u, hu⟩ := IsLocalization.map_units (A.ring (ρ.base U))
      (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)
    refine ⟨(imageUnitEquiv U).symm (u⁻¹ : (A.ring (ρ.base U))ˣ).1 ⊗ₜ pullTot p M U x,
      (ρ.totEquiv M U).injective ?_⟩
    refine (hL _ x).trans ?_
    rw [show imageUnitValue U ((imageUnitEquiv U).symm _) = _ from
      (imageUnitEquiv U).apply_symm_apply (u⁻¹ : (A.ring (ρ.base U))ˣ).1]
    have hx' : A.res (hρ.base_le U) (g ^ n) • ρ.totEquiv M U y = totRes M (hρ.base_le U) x := hx
    rw [← hx', smul_smul, show A.res (hρ.base_le U) (g ^ n) = u from hu.symm, Units.inv_mul,
      one_smul]

end IsSectionOf

end Comorphism

end AlgebraicGeometry.GradedRingDiagram

end
