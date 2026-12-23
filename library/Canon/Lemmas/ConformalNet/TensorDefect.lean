/-
Existence of the tensor product of two defects.
-/
import Canon.ConformalNet.Dual
import Canon.Lemmas.ConformalNet.OrientedTensor

/-!
# The tensor product of two defects

Two defects have a tensor product between any tensor products of their source and of their target
nets: on a bicoloured interval it is the spatial tensor product of the two algebras, and all maps
are tensor products of the two given ones. The maps of white and of black intervals need not be
injective, so tensor products of oriented homomorphisms are first made without that hypothesis.

## Main results

* `ConformalNet.IsOrientedHom.ext_of_tensor`: an oriented homomorphism out of an algebra
  identified with a tensor product is fixed by its values on the two factors.
* `ConformalNet.IsOrientedHom.exists_tensor_map`: the tensor product of two oriented
  homomorphisms.
* `ConformalNet.Net.TensorProduct.hom_ext`: a map out of a tensor product of nets is fixed by its
  values on the two factors.
* `ConformalNet.BicolouredNet.exists_tensorProduct`: existence.
-/

open VonNeumannAlgebra TomitaTakesaki

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace IsOrientedHom

variable {M N M' N' P : VonNeumannAlgCat.{0}} {p : Prop}

/-- A normal homomorphism preserves the orientation. -/
theorem of_hom (Φ : NormalStarAlgHom M.alg N.alg) :
    IsOrientedHom True Φ.toLinear :=
  ⟨_root_.map_one Φ.toStarAlgHom, fun x => StarHomClass.map_star Φ.toStarAlgHom x,
    fun _ x y => _root_.map_mul Φ.toStarAlgHom x y, fun h => absurd True.intro h, Φ.isNormal⟩

/-- **Oriented homomorphisms have a tensor product**, injective or not: an antihomomorphism is
the transpose followed by a homomorphism. -/
theorem exists_tensor_map {φ : M.Elements →ₗ[ℂ] M'.Elements} {ψ : N.Elements →ₗ[ℂ] N'.Elements}
    (hφ : IsOrientedHom p φ) (hψ : IsOrientedHom p ψ) :
    ∃ Φ : (tensorAlg M N).Elements →ₗ[ℂ] (tensorAlg M' N').Elements,
      IsOrientedHom p Φ ∧
        (∀ x, Φ (leftFactor N.alg x) = leftFactor N'.alg (φ x)) ∧
          ∀ y, Φ (rightFactor M.alg y) = rightFactor M'.alg (ψ y) := by
  by_cases hp : p
  · obtain ⟨Φ, hl, hr⟩ := NormalStarAlgHom.exists_tensor (hφ.toNormalStarAlgHom hp)
      (hψ.toNormalStarAlgHom hp)
    exact ⟨NormalStarAlgHom.toLinear (M := tensorAlg M N) (N := tensorAlg M' N') Φ,
      ⟨(of_hom (M := tensorAlg M N) (N := tensorAlg M' N') Φ).map_one,
        (of_hom (M := tensorAlg M N) (N := tensorAlg M' N') Φ).map_star,
        fun _ => (of_hom (M := tensorAlg M N) (N := tensorAlg M' N') Φ).map_mul True.intro,
        fun h => absurd hp h, Φ.isNormal⟩, hl, hr⟩
  · obtain ⟨j, hj⟩ := exists_conjugation M.space
    obtain ⟨k, hk⟩ := exists_conjugation N.space
    let Mt : VonNeumannAlgCat.{0} :=
      { space := M.space
        alg := generated (transpose j '' (M.alg : Set (M.space →L[ℂ] M.space))) }
    let Nt : VonNeumannAlgCat.{0} :=
      { space := N.space
        alg := generated (transpose k '' (N.alg : Set (N.space →L[ℂ] N.space))) }
    let α : M.Elements →ₗ[ℂ] Mt.Elements :=
      { toFun := fun x => ⟨transpose j x.1, subset_generated _ ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add (transpose j) x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul (transpose j) c x.1) }
    let β : N.Elements →ₗ[ℂ] Nt.Elements :=
      { toFun := fun x => ⟨transpose k x.1, subset_generated _ ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add (transpose k) x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul (transpose k) c x.1) }
    have hα : IsOrientedHom p α :=
      ⟨Subtype.ext (transpose_one hj), fun x => Subtype.ext (transpose_star hj x.1),
        fun h => absurd h hp, fun _ x y => Subtype.ext (transpose_mul hj x.1 y.1),
        isNormalMap_transpose hj _⟩
    have hβ : IsOrientedHom p β :=
      ⟨Subtype.ext (transpose_one hk), fun x => Subtype.ext (transpose_star hk x.1),
        fun h => absurd h hp, fun _ x y => Subtype.ext (transpose_mul hk x.1 y.1),
        isNormalMap_transpose hk _⟩
    have hαi : Function.Injective α := fun x y h => Subtype.ext <| by
      have h' := congrArg (transpose j) (congrArg Subtype.val h)
      exact (transpose_transpose hj x.1).symm.trans (h'.trans (transpose_transpose hj y.1))
    have hβi : Function.Injective β := fun x y h => Subtype.ext <| by
      have h' := congrArg (transpose k) (congrArg Subtype.val h)
      exact (transpose_transpose hk x.1).symm.trans (h'.trans (transpose_transpose hk y.1))
    obtain ⟨Φ₀, hΦ₀, -, hl₀, hr₀⟩ := hα.exists_tensor hβ hαi hβi
    obtain ⟨ρ, hρ⟩ := exists_normalStarAlgHom_of_antihom hj φ hφ.map_one hφ.map_star
      (hφ.map_mul_rev hp) hφ.normal
    obtain ⟨σ, hσ⟩ := exists_normalStarAlgHom_of_antihom hk ψ hψ.map_one hψ.map_star
      (hψ.map_mul_rev hp) hψ.normal
    obtain ⟨Θ, hΘl, hΘr⟩ := NormalStarAlgHom.exists_tensor ρ σ
    refine ⟨_, (of_hom (M := tensorAlg Mt Nt) (N := tensorAlg M' N') Θ).comp hΦ₀
      ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩, fun x => ?_, fun y => ?_⟩
    · show Θ (Φ₀ (leftFactor N.alg x)) = _
      rw [hl₀]
      refine (hΘl (α x)).trans (congrArg (leftFactor N'.alg) ?_)
      exact (hρ (α x)).trans (congrArg φ (Subtype.ext (transpose_transpose hj x.1)))
    · show Θ (Φ₀ (rightFactor M.alg y)) = _
      rw [hr₀]
      refine (hΘr (β y)).trans (congrArg (rightFactor M'.alg) ?_)
      exact (hσ (β y)).trans (congrArg ψ (Subtype.ext (transpose_transpose hk y.1)))

/-- **Out of an algebra identified with a tensor product, values on the two factors determine an
oriented homomorphism.** -/
theorem ext_of_tensor {R : VonNeumannAlgCat.{0}} {Φ Ψ : R.Elements →ₗ[ℂ] P.Elements}
    (hΦ : IsOrientedHom p Φ) (hΨ : IsOrientedHom p Ψ)
    (e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg))
    (he : Function.Bijective e.toStarAlgHom)
    (hl : ∀ z x, e z = leftFactor _ x → Φ z = Ψ z)
    (hr : ∀ z y, e z = rightFactor _ y → Φ z = Ψ z) : Φ = Ψ := by
  obtain ⟨ι, hι, hι'⟩ := e.exists_inverse he
  have hback : ∀ z, ι (e z) = z := fun z => congrArg (fun f => f z) hι
  have hforth : ∀ w, e (ι w) = w := fun w => congrArg (fun f => f w) hι'
  have hι₀ := of_hom (M := tensorAlg M N) (N := R) ι
  have hiff : p ↔ (p ↔ True) := ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩
  have h := (hΦ.comp hι₀ hiff).tensor_ext (hΨ.comp hι₀ hiff) (fun x => hl _ x (hforth _))
    fun y => hr _ y (hforth _)
  refine LinearMap.ext fun z => ?_
  have h' := LinearMap.congr_fun h (e z)
  change Φ (ι (e z)) = Ψ (ι (e z)) at h'
  rwa [hback] at h'

end IsOrientedHom

namespace Net.TensorProduct

variable {A A' P : Net} {N : VonNeumannAlgCat.{0}} {p : Prop}

/-- **Oriented maps out of a tensor product of nets are fixed by their values on the two
factors.** -/
theorem hom_ext (τ : Net.TensorProduct A A' P) {K : Interval}
    {Φ Ψ : (P.alg K).Elements →ₗ[ℂ] N.Elements} (hΦ : IsOrientedHom p Φ) (hΨ : IsOrientedHom p Ψ)
    (hl : ∀ z x, τ.iso K z = leftFactor _ x → Φ z = Ψ z)
    (hr : ∀ z y, τ.iso K z = rightFactor _ y → Φ z = Ψ z) : Φ = Ψ :=
  hΦ.ext_of_tensor hΨ (τ.iso K) (τ.bijective K) hl hr

end Net.TensorProduct

namespace BiInterval

/-- Orientation of a composite of embeddings of bicoloured intervals. -/
theorem Emb.isPreserving_comp {I J K : BiInterval} (g : Emb J K) (f : Emb I J) :
    (g.comp f).IsPreserving ↔ (g.IsPreserving ↔ f.IsPreserving) := by
  show I.positive = K.positive ↔ (J.positive = K.positive ↔ I.positive = J.positive)
  cases I.positive <;> cases J.positive <;> cases K.positive <;> simp

/-- Orientation of a white interval composed with an embedding into it. -/
theorem WhiteEmb.isPreserving_comp {K L : Interval} {I : BiInterval} (g : WhiteEmb L I)
    (f : Interval.Emb K L) : (g.comp f).IsPreserving ↔ (g.IsPreserving ↔ f.IsPreserving) := by
  show ((g.toEmb.comp f).IsPreserving ↔ _) ↔ ((g.toEmb.IsPreserving ↔ _) ↔ f.IsPreserving)
  rw [Interval.Emb.isPreserving_comp]
  tauto

/-- Orientation of a black interval composed with an embedding into it. -/
theorem BlackEmb.isPreserving_comp {K L : Interval} {I : BiInterval} (g : BlackEmb L I)
    (f : Interval.Emb K L) : (g.comp f).IsPreserving ↔ (g.IsPreserving ↔ f.IsPreserving) := by
  show ((g.toEmb.comp f).IsPreserving ↔ _) ↔ ((g.toEmb.IsPreserving ↔ _) ↔ f.IsPreserving)
  rw [Interval.Emb.isPreserving_comp]
  tauto

/-- Orientation of a white interval carried along an embedding. -/
theorem Emb.isPreserving_compWhite {K : Interval} {I J : BiInterval} (f : Emb I J)
    (g : WhiteEmb K I) : (f.compWhite g).IsPreserving ↔ (f.IsPreserving ↔ g.IsPreserving) := by
  show ((f.toEmb.comp g.toEmb).IsPreserving ↔ _) ↔
    (I.positive = J.positive ↔ (g.toEmb.IsPreserving ↔ _))
  rw [Interval.Emb.isPreserving_comp, iff_true_intro (show f.toEmb.IsPreserving from f.strictMono)]
  cases I.positive <;> cases J.positive <;> simp

/-- Orientation of a black interval carried along an embedding. -/
theorem Emb.isPreserving_compBlack {K : Interval} {I J : BiInterval} (f : Emb I J)
    (g : BlackEmb K I) : (f.compBlack g).IsPreserving ↔ (f.IsPreserving ↔ g.IsPreserving) := by
  show ((f.toEmb.comp g.toEmb).IsPreserving ↔ _) ↔
    (I.positive = J.positive ↔ (g.toEmb.IsPreserving ↔ _))
  rw [Interval.Emb.isPreserving_comp, iff_true_intro (show f.toEmb.IsPreserving from f.strictMono)]
  cases I.positive <;> cases J.positive <;> simp

end BiInterval

namespace BicolouredNet

variable {A A' B B' P Q : Net}

/-- Two defects have a tensor product whose algebras are the spatial tensor products. -/
theorem exists_tensorProduct_alg (τ : Net.TensorProduct A A' P) (σ : Net.TensorProduct B B' Q)
    (D : BicolouredNet A B) (E : BicolouredNet A' B') :
    ∃ F : BicolouredNet P Q, (∀ I, F.alg I = tensorAlg (D.alg I) (E.alg I)) ∧
      Nonempty (BicolouredNet.TensorProduct τ σ D E F) := by
  have hM : ∀ {I J : BiInterval} (f : BiInterval.Emb I J),
      ∃ Φ : (tensorAlg (D.alg I) (E.alg I)).Elements →ₗ[ℂ]
          (tensorAlg (D.alg J) (E.alg J)).Elements,
        IsOrientedHom f.IsPreserving Φ ∧ Function.Injective Φ ∧
          (∀ x, Φ (leftFactor (E.alg I).alg x) = leftFactor (E.alg J).alg (D.map f x)) ∧
            ∀ y, Φ (rightFactor (D.alg I).alg y) = rightFactor (D.alg J).alg (E.map f y) :=
    fun f => (D.map_oriented f).exists_tensor (E.map_oriented f) (D.map_injective f)
      (E.map_injective f)
  have hW : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I),
      ∃ Φ : (P.alg K).Elements →ₗ[ℂ] (tensorAlg (D.alg I) (E.alg I)).Elements,
        IsOrientedHom g.IsPreserving Φ ∧
          (∀ z x, τ.iso K z = leftFactor _ x → Φ z = leftFactor _ (D.white g x)) ∧
            ∀ z y, τ.iso K z = rightFactor _ y → Φ z = rightFactor _ (E.white g y) := by
    intro K I g
    obtain ⟨Φ, hΦ, hl, hr⟩ := (D.white_oriented g).exists_tensor_map (E.white_oriented g)
    refine ⟨_, hΦ.comp (IsOrientedHom.of_hom (N := tensorAlg (A.alg K) (A'.alg K)) (τ.iso K))
      ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩, fun z x hz => ?_,
      fun z y hz => ?_⟩
    · show Φ (τ.iso K z) = _
      rw [hz]
      exact hl x
    · show Φ (τ.iso K z) = _
      rw [hz]
      exact hr y
  have hB : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I),
      ∃ Φ : (Q.alg K).Elements →ₗ[ℂ] (tensorAlg (D.alg I) (E.alg I)).Elements,
        IsOrientedHom g.IsPreserving Φ ∧
          (∀ z x, σ.iso K z = leftFactor _ x → Φ z = leftFactor _ (D.black g x)) ∧
            ∀ z y, σ.iso K z = rightFactor _ y → Φ z = rightFactor _ (E.black g y) := by
    intro K I g
    obtain ⟨Φ, hΦ, hl, hr⟩ := (D.black_oriented g).exists_tensor_map (E.black_oriented g)
    refine ⟨_, hΦ.comp (IsOrientedHom.of_hom (N := tensorAlg (B.alg K) (B'.alg K)) (σ.iso K))
      ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩, fun z x hz => ?_,
      fun z y hz => ?_⟩
    · show Φ (σ.iso K z) = _
      rw [hz]
      exact hl x
    · show Φ (σ.iso K z) = _
      rw [hz]
      exact hr y
  choose Φ hΦ hinj hl hr using @hM
  choose W hWo hWl hWr using @hW
  choose V hVo hVl hVr using @hB
  let F : BicolouredNet P Q :=
    { alg := fun I => tensorAlg (D.alg I) (E.alg I)
      map := fun f => Φ f
      white := fun g => W g
      black := fun g => V g
      map_oriented := fun f => hΦ f
      white_oriented := fun g => hWo g
      black_oriented := fun g => hVo g
      map_injective := fun f => hinj f
      map_id := fun I z => by
        have hid : IsOrientedHom (BiInterval.Emb.id I).IsPreserving
            (LinearMap.id : (tensorAlg (D.alg I) (E.alg I)).Elements →ₗ[ℂ] _) :=
          ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun h => absurd rfl h,
            (NormalStarAlgHom.id _).isNormal⟩
        exact LinearMap.congr_fun ((hΦ (BiInterval.Emb.id I)).tensor_ext hid
          (fun x => (hl _ x).trans (congrArg _ (D.map_id I x)))
          fun y => (hr _ y).trans (congrArg _ (E.map_id I y))) z
      map_comp := fun {I J K} g f z =>
        LinearMap.congr_fun ((hΦ (g.comp f)).tensor_ext
          ((hΦ g).comp (hΦ f) (BiInterval.Emb.isPreserving_comp g f))
          (fun x => (hl _ x).trans ((congrArg _ (D.map_comp g f x)).trans
            ((hl g _).symm.trans (congrArg (Φ g) (hl f x).symm))))
          fun y => (hr _ y).trans ((congrArg _ (E.map_comp g f y)).trans
            ((hr g _).symm.trans (congrArg (Φ g) (hr f y).symm)))) z
      white_comp := fun {K L I} g f z =>
        LinearMap.congr_fun (τ.hom_ext (hWo (g.comp f))
          ((hWo g).comp (P.isOrientedHom f) (BiInterval.WhiteEmb.isPreserving_comp g f))
          (fun w x hw => (hWl _ w x hw).trans ((congrArg _ (D.white_comp g f x)).trans
            (hWl g _ _ (τ.map_left f w x hw)).symm))
          fun w y hw => (hWr _ w y hw).trans ((congrArg _ (E.white_comp g f y)).trans
            (hWr g _ _ (τ.map_right f w y hw)).symm)) z
      black_comp := fun {K L I} g f z =>
        LinearMap.congr_fun (σ.hom_ext (hVo (g.comp f))
          ((hVo g).comp (Q.isOrientedHom f) (BiInterval.BlackEmb.isPreserving_comp g f))
          (fun w x hw => (hVl _ w x hw).trans ((congrArg _ (D.black_comp g f x)).trans
            (hVl g _ _ (σ.map_left f w x hw)).symm))
          fun w y hw => (hVr _ w y hw).trans ((congrArg _ (E.black_comp g f y)).trans
            (hVr g _ _ (σ.map_right f w y hw)).symm)) z
      map_white := fun {K I J} f g z =>
        LinearMap.congr_fun (τ.hom_ext (hWo (f.compWhite g))
          ((hΦ f).comp (hWo g) (BiInterval.Emb.isPreserving_compWhite f g))
          (fun w x hw => (hWl _ w x hw).trans ((congrArg _ (D.map_white f g x)).trans
            ((hl f _).symm.trans (congrArg (Φ f) (hWl g w x hw).symm))))
          fun w y hw => (hWr _ w y hw).trans ((congrArg _ (E.map_white f g y)).trans
            ((hr f _).symm.trans (congrArg (Φ f) (hWr g w y hw).symm)))) z
      map_black := fun {K I J} f g z =>
        LinearMap.congr_fun (σ.hom_ext (hVo (f.compBlack g))
          ((hΦ f).comp (hVo g) (BiInterval.Emb.isPreserving_compBlack f g))
          (fun w x hw => (hVl _ w x hw).trans ((congrArg _ (D.map_black f g x)).trans
            ((hl f _).symm.trans (congrArg (Φ f) (hVl g w x hw).symm))))
          fun w y hw => (hVr _ w y hw).trans ((congrArg _ (E.map_black f g y)).trans
            ((hr f _).symm.trans (congrArg (Φ f) (hVr g w y hw).symm)))) z }
  exact ⟨F, fun _ => rfl, ⟨{
    iso := fun I => NormalStarAlgHom.id _
    bijective := fun I => Function.bijective_id
    map_left := fun {I J} f z x hz => (congrArg (Φ f) hz).trans (hl f x)
    map_right := fun {I J} f z y hz => (congrArg (Φ f) hz).trans (hr f y)
    white_left := fun g z x hz => hWl g z x hz
    white_right := fun g z y hz => hWr g z y hz
    black_left := fun g z x hz => hVl g z x hz
    black_right := fun g z y hz => hVr g z y hz }⟩⟩

/-- **Two defects have a tensor product**, between any tensor products of their nets. -/
theorem exists_tensorProduct (τ : Net.TensorProduct A A' P) (σ : Net.TensorProduct B B' Q)
    (D : BicolouredNet A B) (E : BicolouredNet A' B') :
    ∃ F : BicolouredNet P Q, Nonempty (BicolouredNet.TensorProduct τ σ D E F) :=
  (exists_tensorProduct_alg τ σ D E).imp fun _ h => h.2

end BicolouredNet

end ConformalNet
