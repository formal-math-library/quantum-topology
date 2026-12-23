/-
Horizontal fusion of sectors turned upside down.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.Dual.Turned
import Canon.Lemmas.VonNeumann.TransposeBimodule.Opposite
import Canon.Lemmas.VonNeumann.TransposeBimodule.Transport
import Canon.Lemmas.ConformalNet.Coercions

/-!
# Horizontal fusion of turned sectors

Turning the circle upside down reflects the interval along which two sectors are glued and keeps
the order of the two.  The reflection gives an antiautomorphism of the algebra of that interval,
with it every standard form gives one on the same space, and the two gluings differ by an
antiunitary map.  Hence the turned sectors fuse horizontally to the turned fusion, with the
fusions of the upper and of the lower defects exchanged.

## Main results

* `ConformalNet.Sector.Gluing.exists_turned`: the gluing of turned sectors.
* `ConformalNet.Sector.IsHorizontalFusion.turned`: the turned fusion is the fusion of the turned
  sectors.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

/-- The reflection of the gluing interval about its middle. -/
def gluingReflect : Interval.Emb gluingInterval gluingInterval :=
  Interval.Emb.reflect 0 (by norm_num [gluingInterval]) (by norm_num [gluingInterval])

/-- It is an involution. -/
theorem gluingReflect_comp_self :
    gluingReflect.comp gluingReflect = Interval.Emb.id gluingInterval :=
  Interval.Emb.ext (funext fun t => Subtype.ext (by
    show (0 : ℝ) - (0 - (t : ℝ)) = t
    ring))

/-- It reverses the orientation. -/
theorem not_isPreserving_gluingReflect : ¬ gluingReflect.IsPreserving :=
  Interval.Emb.not_isPreserving_reflect (0 : ℝ) (by norm_num [gluingInterval])
    (by norm_num [gluingInterval])

variable {A B C : Net}

/-- The reflection squares to the identity on the algebra. -/
theorem Net.map_gluingReflect_map (B : Net) (y : (B.alg gluingInterval).Elements) :
    B.map gluingReflect (B.map gluingReflect y) = y := by
  rw [← B.map_comp, gluingReflect_comp_self, B.map_id]

/-- A standard form of the algebra of the gluing interval read through the reflection: on the
same space the algebra acts from the left as its reflection did from the right. -/
def reflectedStandard (S : StandardForm (B.alg gluingInterval).alg) :
    StandardForm (B.alg gluingInterval).alg :=
  S.opposite (B.map gluingReflect) (B.map_one _) (B.map_star _)
    (B.map_mul_rev _ not_isPreserving_gluingReflect) (B.map_normal _)
    (Function.Involutive.bijective B.map_gluingReflect_map)

namespace Sector

variable {D E : BicolouredNet A B} {D' E' : BicolouredNet B C}

/-- The gluing interval of a turned sector, seen from the right, is reflected. -/
theorem turned_firstBimodule_right (H : Sector D E) {j : H.space ≃ₗᵢ⋆[ℂ] H.space}
    (hj : ∀ v, j (j v) = v) (y : (B.alg gluingInterval).Elements) :
    ((H.turned hj).firstBimodule.right y).unop =
      transpose j (H.firstBimodule.right (B.map gluingReflect y)).unop := by
  refine congrArg (transpose j) ?_
  show H.black _ _ (B.map _ (B.map toGluingBlack y)) =
    H.black _ _ (B.map toGluingBlack (B.map gluingReflect y))
  refine (H.black_incl isBlack_gluingBlack.mirrorAtBlack isBlack_gluingBlack
    (by norm_num [gluingBlack, Interval.mirrorAtBlack])
    (by norm_num [gluingBlack, Interval.mirrorAtBlack]) _).symm.trans ?_
  rw [← B.map_comp, ← B.map_comp, ← B.map_comp]
  refine congrArg (fun g => H.black _ _ (B.map g y))
    (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
  show (2 : ℝ) - (1 - (t : ℝ)) = 1 - (0 - (t : ℝ))
  ring

/-- The gluing interval of a turned sector, seen from the left, is reflected. -/
theorem turned_secondBimodule_left (K : Sector D' E') {k : K.space ≃ₗᵢ⋆[ℂ] K.space}
    (hk : ∀ v, k (k v) = v) (y : (B.alg gluingInterval).Elements) :
    (K.turned hk).secondBimodule.left y =
      transpose k (K.secondBimodule.left (B.map gluingReflect y)) := by
  refine congrArg (transpose k) ?_
  show K.white _ _ (B.map _ (B.map toGluingWhite y)) =
    K.white _ _ (B.map toGluingWhite (B.map gluingReflect y))
  refine (K.white_incl isWhite_gluingWhite.mirrorAtWhite isWhite_gluingWhite
    (by norm_num [gluingWhite, Interval.mirrorAtWhite])
    (by norm_num [gluingWhite, Interval.mirrorAtWhite]) _).symm.trans ?_
  rw [← B.map_comp, ← B.map_comp, ← B.map_comp]
  refine congrArg (fun g => K.white _ _ (B.map g y))
    (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
  show (-2 : ℝ) - ((t : ℝ) + -1) = 0 - (t : ℝ) + -1
  ring

variable {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {F₁ F₂ : BicolouredNet A C}
  {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂}
  {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector F₁ F₂}

/-- **The gluing of two turned sectors is an antiunitary image of theirs.** Operators on either
factor go to operators on the same factor. -/
theorem Gluing.exists_turned (G : Gluing H K) {j : H.space ≃ₗᵢ⋆[ℂ] H.space}
    (hj : ∀ v, j (j v) = v) {k : K.space ≃ₗᵢ⋆[ℂ] K.space} (hk : ∀ v, k (k v) = v) :
    ∃ (G' : Gluing (H.turned hj) (K.turned hk)) (e : G'.space ≃ₗᵢ⋆[ℂ] G.space),
      (∀ (a' : (H.turned hj).space →L[ℂ] (H.turned hj).space) (T' : G'.space →L[ℂ] G'.space)
          (a : H.space →L[ℂ] H.space) (T : G.space →L[ℂ] G.space),
        (∀ v, j (a' v) = a (j v)) → (∀ z, e (T' z) = T (e z)) →
          G.ActsOnFirst a T → G'.ActsOnFirst a' T') ∧
      ∀ (b' : (K.turned hk).space →L[ℂ] (K.turned hk).space) (T' : G'.space →L[ℂ] G'.space)
          (b : K.space →L[ℂ] K.space) (T : G.space →L[ℂ] G.space),
        (∀ v, k (b' v) = b (k v)) → (∀ z, e (T' z) = T (e z)) →
          G.ActsOnSecond b T → G'.ActsOnSecond b' T' := by
  obtain ⟨R⟩ := (reflectedStandard G.std).nonempty_relativeTensorProduct
    (H.turned hj).firstBimodule (K.turned hk).secondBimodule
  set G' : Gluing (H.turned hj) (K.turned hk) := ⟨reflectedStandard G.std, R⟩
  let θ : (B.alg gluingInterval).Elements → (B.alg gluingInterval).Elements :=
    fun y => B.map gluingReflect (star y)
  have hrep : ∀ y v, G.std.J ((reflectedStandard G.std).rep y v) =
      G.std.rep (θ y) (G.std.J v) := fun y v => by
    have h : G.std.rep (θ y) (G.std.J v) =
        G.std.J ((reflectedStandard G.std).rep (star (star y)) (G.std.J (G.std.J v))) :=
      (reflectedStandard G.std).right_apply (star y) (G.std.J v)
    rw [star_star] at h
    exact (congrArg (fun u : G.std.space => G.std.J ((reflectedStandard G.std).rep y u))
      (G.std.J_J v).symm).trans h.symm
  have hright : ∀ y v, G.std.J (((reflectedStandard G.std).right y).unop v) =
      (G.std.right (θ y)).unop (G.std.J v) := fun y v => by
    refine Eq.trans ?_ (G.std.right_apply _ _).symm
    show G.std.J (G.std.rep (B.map gluingReflect y) v) =
      G.std.J (G.std.rep (star (B.map gluingReflect (star y))) (G.std.J (G.std.J v)))
    rw [B.map_star, star_star]
    exact congrArg (fun u : G.std.space => G.std.J (G.std.rep (B.map gluingReflect y) u))
      (G.std.J_J v).symm
  have hX : ∀ y v, j (((H.turned hj).firstBimodule.right y).unop v) =
      (H.firstBimodule.right (θ y)).unop (j v) := fun y v => by
    refine (congrArg j (DFunLike.congr_fun (H.turned_firstBimodule_right hj y) v)).trans
      ((hj _).trans ?_)
    show _ = (H.firstBimodule.right (B.map gluingReflect (star y))).unop (j v)
    rw [B.map_star, map_star, MulOpposite.unop_star]
    rfl
  have hY : ∀ y v, k ((K.turned hk).secondBimodule.left y v) =
      K.secondBimodule.left (θ y) (k v) := fun y v => by
    refine (congrArg k (DFunLike.congr_fun (K.turned_secondBimodule_left hk y) v)).trans
      ((hk _).trans ?_)
    show _ = K.secondBimodule.left (B.map gluingReflect (star y)) (k v)
    rw [B.map_star, map_star]
    rfl
  have hθ : ∀ y, θ (θ y) = y := fun y => by
    show B.map gluingReflect (star (B.map gluingReflect (star y))) = y
    rw [← B.map_star, star_star, B.map_gluingReflect_map]
  obtain ⟨e, he⟩ := G.product.exists_antiunitary G'.product θ (fun y => ⟨θ y, hθ y⟩)
    G.std.J hrep hright j hX k hY
  have hback : ∀ η : G'.std.boundedVectors (H.turned hj).firstBimodule,
      ∃ ξ : G.std.boundedVectors H.firstBimodule, ∀ v, ξ.1 (G.std.J v) = j (η.1 v) := fun η => by
    refine ⟨⟨conjComp G.std.J j η.1, StandardForm.mem_boundedVectors.2 fun y =>
      ContinuousLinearMap.ext fun v => ?_⟩, fun v => congrArg (fun u => j (η.1 u)) (G.std.J_J v)⟩
    obtain ⟨v, rfl⟩ := G.std.J.surjective v
    rw [← hθ y]
    show j (η.1 (G.std.J ((G.std.right (θ (θ y))).unop (G.std.J v)))) =
      (H.firstBimodule.right (θ (θ y))).unop (j (η.1 (G.std.J (G.std.J v))))
    refine ((congrArg (fun u : G.std.space => j (η.1 (G.std.J u))) (hright (θ y) v).symm).trans
      ?_)
    refine Eq.trans ?_ (congrArg (fun u : G.std.space =>
      (H.firstBimodule.right (θ (θ y))).unop (j (η.1 u))) (G.std.J_J v).symm)
    refine Eq.trans ?_ (hX (θ y) (η.1 v))
    exact (congrArg (fun u => j (η.1 u)) (G.std.J_J _)).trans
      (congrArg j (DFunLike.congr_fun (StandardForm.mem_boundedVectors.1 η.2 (θ y)) v))
  refine ⟨G', e, fun a' T' a T ha hT hab η η' x hη => e.injective ?_,
    fun b' T' b T hb hT hab η x => e.injective ?_⟩
  · obtain ⟨ξ, hξ⟩ := hback η
    obtain ⟨ξ', hξ'⟩ := hback η'
    rw [hT, he η ξ x hξ, he η' ξ' x hξ']
    refine hab ξ ξ' (k x) (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨v, rfl⟩ := G.std.J.surjective w
    show ξ'.1 (G.std.J v) = a (ξ.1 (G.std.J v))
    rw [hξ, hξ']
    exact (congrArg j (DFunLike.congr_fun hη v)).trans (ha _)
  · obtain ⟨ξ, hξ⟩ := hback η
    rw [hT, he η ξ x hξ, he η ξ (b' x) hξ]
    exact (hab ξ (k x)).trans (congrArg (fun z => G.product.tmul ξ z) (hb x).symm)

/-- **Turning keeps horizontal fusion**, exchanging the fusions of the two defects. -/
theorem IsHorizontalFusion.turned (h : IsHorizontalFusion φ ψ H K L)
    {j : H.space ≃ₗᵢ⋆[ℂ] H.space} (hj : ∀ v, j (j v) = v)
    {k : K.space ≃ₗᵢ⋆[ℂ] K.space} (hk : ∀ v, k (k v) = v)
    {l : L.space ≃ₗᵢ⋆[ℂ] L.space} (hl : ∀ v, l (l v) = v) :
    IsHorizontalFusion ψ φ (H.turned hj) (K.turned hk) (L.turned hl) := by
  obtain ⟨G, U, hw, hb, hu₁, hu₂, hl₁, hl₂⟩ := h
  obtain ⟨G', e, hef, hes⟩ := G.exists_turned hj hk
  let W : G'.space ≃ₗᵢ[ℂ] (L.turned hl).space := (e.trans U).trans l
  have hW : ∀ (b : L.space →L[ℂ] L.space) (z : G'.space),
      e (W.symm (transpose l b (W z))) = U.symm (star b (U (e z))) := fun b z => by
    refine U.injective (l.injective ?_)
    show W (W.symm (transpose l b (W z))) = l (U (U.symm (star b (U (e z)))))
    refine (W.apply_symm_apply _).trans ?_
    rw [U.apply_symm_apply]
    exact congrArg (fun u => l (star b u)) (hl (U (e z)))
  have hfirst : ∀ (a : H.space →L[ℂ] H.space) (b : L.space →L[ℂ] L.space),
      G.ActsOnFirst (star a) ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L
        star b ∘L (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) →
      G'.ActsOnFirst (transpose j a)
        ((W.symm.toContinuousLinearEquiv : (L.turned hl).space →L[ℂ] G'.space) ∘L
          transpose l b ∘L (W.toContinuousLinearEquiv : G'.space →L[ℂ] (L.turned hl).space)) :=
    fun a b => hef _ _ _ _ (fun v => hj _) (hW b)
  have hsecond : ∀ (a : K.space →L[ℂ] K.space) (b : L.space →L[ℂ] L.space),
      G.ActsOnSecond (star a) ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L
        star b ∘L (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) →
      G'.ActsOnSecond (transpose k a)
        ((W.symm.toContinuousLinearEquiv : (L.turned hl).space →L[ℂ] G'.space) ∘L
          transpose l b ∘L (W.toContinuousLinearEquiv : G'.space →L[ℂ] (L.turned hl).space)) :=
    fun a b => hes _ _ _ _ (fun v => hk _) (hW b)
  have hcl : ∀ I : BiInterval, BiInterval.IsLeftContinuation I.flip
      (I.leftPart.flip : BiInterval.Emb I.leftPart I.reverse.leftPart) :=
    fun I x' => ⟨fun _ => rfl, fun x hx _ => hx.symm⟩
  have hcr : ∀ I : BiInterval, BiInterval.IsRightContinuation I.flip
      (I.rightPart.flip : BiInterval.Emb I.rightPart I.reverse.rightPart) :=
    fun I x' => ⟨fun _ => rfl, fun x hx _ => hx.symm⟩
  refine ⟨G', W, fun J hJ x => hfirst _ _ ?_, fun J hJ y => hsecond _ _ ?_,
    fun I hI x => hfirst _ _ ?_, fun I hI y => hsecond _ _ ?_, fun I hI x => hfirst _ _ ?_,
    fun I hI y => hsecond _ _ ?_⟩
  · have h := hw _ hJ.mirrorAtWhite (star (A.map J.toMirrorAtWhite x))
    rwa [map_star, map_star] at h
  · have h := hb _ hJ.mirrorAtBlack (star (C.map J.toMirrorAtBlack y))
    rwa [map_star, map_star] at h
  · have h := hl₁ _ hI.isLower_reverse (E₁.map I.leftPart.flip (star x))
    erw [ψ.left_natural I.flip _ (hcl I), map_star (ψ.left I).toStarAlgHom,
      (F₂.map_oriented I.flip).map_star, map_star (L.lower _ _),
      (E₁.map_oriented I.leftPart.flip).map_star, map_star (H.lower _ _)] at h
    exact h
  · have h := hl₂ _ hI.isLower_reverse (E₂.map I.rightPart.flip (star y))
    erw [ψ.right_natural I.flip _ (hcr I), map_star (ψ.right I).toStarAlgHom,
      (F₂.map_oriented I.flip).map_star, map_star (L.lower _ _),
      (E₂.map_oriented I.rightPart.flip).map_star, map_star (K.lower _ _)] at h
    exact h
  · have h := hu₁ _ hI.isUpper_reverse (D₁.map I.leftPart.flip (star x))
    erw [φ.left_natural I.flip _ (hcl I), map_star (φ.left I).toStarAlgHom,
      (F₁.map_oriented I.flip).map_star, map_star (L.upper _ _),
      (D₁.map_oriented I.leftPart.flip).map_star, map_star (H.upper _ _)] at h
    exact h
  · have h := hu₂ _ hI.isUpper_reverse (D₂.map I.rightPart.flip (star y))
    erw [φ.right_natural I.flip _ (hcr I), map_star (φ.right I).toStarAlgHom,
      (F₁.map_oriented I.flip).map_star, map_star (L.upper _ _),
      (D₂.map_oriented I.rightPart.flip).map_star, map_star (K.upper _ _)] at h
    exact h

end Sector

end ConformalNet
