/-
The annulus of the triangle carried to the gluing of two folded circles.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleBuild
import Canon.Lemmas.ConformalNet.Dual.CircleCovariance
import Canon.Lemmas.ConformalNet.Dual.CounitSector
import Canon.Lemmas.VonNeumann.ConnesFusion.Transport

/-!
# Transport of the annulus

A diffeomorphism of the circle equal to `t ↦ 2 t - 4` on `[7/6, 17/6]` carries the two gluing arcs
of the counit sector to those of the vacuum sector of the coevaluation, and so does a unitary that
implements it. Hence the gluing of the counit sector with any sector is that of the vacuum sector,
an arc moved by the diffeomorphism on the first space and nothing on the second.

## Main results

* `ConformalNet.Sector.Gluing.exists_transport`: gluings transported along the first sector.
* `ConformalNet.Net.IsEvaluation.exists_annulusTransport`: the transport of the annulus.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A A' B C : Net}

/-- **Transport of a gluing.** A unitary between first sectors that intertwines the actions of
the gluing interval gives one of the gluings; intertwined operators of the first spaces go to
operators that act on the first space and operators on the second space stay so. -/
theorem Sector.Gluing.exists_transport {D₁ E₁ : BicolouredNet A B} {D₁' E₁' : BicolouredNet A' B}
    {D₂ E₂ : BicolouredNet B C} {H : Sector D₁ E₁} {H' : Sector D₁' E₁'} {K : Sector D₂ E₂}
    (G : Sector.Gluing H K) (G' : Sector.Gluing H' K) (V : H'.space ≃ₗᵢ[ℂ] H.space)
    (hV : ∀ y v, V ((H'.firstBimodule.right y).unop v) = (H.firstBimodule.right y).unop (V v)) :
    ∃ (J₀ : G'.std.space ≃ₗᵢ[ℂ] G.std.space) (W : G'.space ≃ₗᵢ[ℂ] G.space),
      (∀ (η : G'.std.boundedVectors H'.firstBimodule) (ξ : G.std.boundedVectors H.firstBimodule)
        (x : K.space), (∀ v, ξ.1 (J₀ v) = V (η.1 v)) →
          W (G'.product.tmul η x) = G.product.tmul ξ x) ∧
      (∀ (a : H.space →L[ℂ] H.space) (a' : H'.space →L[ℂ] H'.space)
        (T : G'.space →L[ℂ] G'.space), (∀ v, V (a' v) = a (V v)) → G'.ActsOnFirst a' T →
          G.ActsOnFirst a (W.conjStarAlgEquiv T)) ∧
      ∀ (b : K.space →L[ℂ] K.space) (T : G'.space →L[ℂ] G'.space), G'.ActsOnSecond b T →
        G.ActsOnSecond b (W.conjStarAlgEquiv T) := by
  obtain ⟨J₀, W, hW, hex⟩ := G.product.exists_transportFirst G'.product V hV
  refine ⟨J₀, W, hW, fun a a' T ha hT ξ ξ' x hξ => ?_, fun b T hT ξ x => ?_⟩
  · obtain ⟨η, hη⟩ := hex ξ
    obtain ⟨η', hη'⟩ := hex ξ'
    show W (T (W.symm (G.product.tmul ξ x))) = G.product.tmul ξ' x
    rw [← hW η ξ x hη, W.symm_apply_apply, hT η η' x ?_, hW η' ξ' x hη']
    refine ContinuousLinearMap.ext fun v => V.injective ?_
    exact (hη' v).symm.trans ((DFunLike.congr_fun hξ (J₀ v)).trans
      ((congrArg a (hη v)).trans (ha _).symm))
  · obtain ⟨η, hη⟩ := hex ξ
    show W (T (W.symm (G.product.tmul ξ x))) = G.product.tmul ξ (b x)
    rw [← hW η ξ x hη, W.symm_apply_apply, hT η x, hW η ξ (b x) hη]

namespace Net.IsEvaluation

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T} (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  {ρ : TensorProduct T trivial T} {κ : TensorProduct trivial T T} {F : BicolouredNet T T}
  (tp : BicolouredNet.TensorProduct ρ κ r s F) (hA : A.IsConformal) (C : CircleRep A)
  (hu : UnitsStandard ρ κ)

/-- An implementer of such a diffeomorphism carries the gluing arcs of the counit sector to those
of the vacuum sector of the coevaluation. -/
theorem conj_gluingBlack {D : ℝ → ℝ} (hD : IsCircleDiffeo D)
    (haff : ∀ t, 7 / 6 ≤ t → t ≤ 17 / 6 → D t = 2 * t - 4)
    {V : unitary (C.space →L[ℂ] C.space)} (hV : C.Implements V D)
    (z : (T.alg gluingBlack).Elements) :
    (V : C.space →L[ℂ] C.space) *
        C.halvedAct hA τ gluingBlack (-2) 2 isBlack_gluingBlack.separated_halved z *
          star (V : C.space →L[ℂ] C.space) =
      IsCoevaluation.blackAct τ.swap hA C gluingBlack isBlack_gluingBlack z := by
  have hJ := isBlack_gluingBlack.separated_halved
  let π : (T.alg gluingBlack).Elements →⋆ₐ[ℂ] (C.space →L[ℂ] C.space) :=
    ((Unitary.conjStarAlgAut ℂ (C.space →L[ℂ] C.space) V :
      (C.space →L[ℂ] C.space) →⋆ₐ[ℂ] (C.space →L[ℂ] C.space))).comp
      (C.halvedAct hA τ gluingBlack (-2) 2 hJ)
  have hπ : ∀ z, π z = (V : C.space →L[ℂ] C.space) *
      C.halvedAct hA τ gluingBlack (-2) 2 hJ z * star (V : C.space →L[ℂ] C.space) := fun z => rfl
  have hπn : IsNormalMap fun z => π z := by
    have h := IsNormalMap.compress (C.halvedAct_normal hA τ hJ)
      (star (V : C.space →L[ℂ] C.space)) (by
        rw [norm_star]
        rcases subsingleton_or_nontrivial (C.space →L[ℂ] C.space) with h | h
        · simp [Subsingleton.elim (V : C.space →L[ℂ] C.space) 0]
        · exact (CStarRing.norm_coe_unitary V).le)
    convert h using 2 with z
    rw [hπ, ← ContinuousLinearMap.star_eq_adjoint, star_star, mul_assoc]
    rfl
  show π z = _
  refine C.eq_tensorAct hA τ.swap isBlack_gluingBlack.separated
    (NormalStarAlgHom.id (A.alg gluingBlack.reverse).alg)
    (NormalStarAlgHom.id (A.alg gluingBlack).alg) π hπn (fun y => ?_) (fun x => ?_) z
  · rw [τ.swap_first, hπ]
    refine (congrArg (fun w => (V : C.space →L[ℂ] C.space) * w * star (V : C.space →L[ℂ] C.space))
      (C.halvedAct_second hA τ hJ y)).trans ?_
    obtain ⟨hlo, hhi⟩ : gluingBlack.lo = 1 / 3 ∧ gluingBlack.hi = 5 / 3 := ⟨rfl, rfl⟩
    let f : Interval.Emb (gluingBlack.reverse.halved 2) gluingBlack.reverse :=
      Interval.Emb.ofFun D hD.contDiff (fun t _ => (hD.deriv_pos t).ne') fun t ht => by
        obtain ⟨h₁, h₂⟩ : -gluingBlack.hi / 2 + 2 ≤ t ∧ t ≤ -gluingBlack.lo / 2 + 2 := ht
        rw [haff t (by linarith) (by linarith)]
        exact ⟨show -gluingBlack.hi ≤ 2 * t - 4 by linarith,
          show 2 * t - 4 ≤ -gluingBlack.lo by linarith⟩
    refine (hV hJ.right_length isBlack_gluingBlack.separated.left_length f (fun _ => rfl) _).trans
      ((congrArg (C.act _ _) (A.map_comp f _ y)).symm.trans ?_)
    refine (C.act_incl isBlack_gluingBlack.separated.left_length _ _ (fun t => ?_) y)
    show D ((t : ℝ) / 2 + 2) = t
    obtain ⟨h₁, h₂⟩ : -gluingBlack.hi ≤ (t : ℝ) ∧ (t : ℝ) ≤ -gluingBlack.lo := t.2
    rw [haff _ (by linarith) (by linarith)]
    ring
  · rw [τ.swap_second, hπ]
    refine (congrArg (fun w => (V : C.space →L[ℂ] C.space) * w * star (V : C.space →L[ℂ] C.space))
      (C.halvedAct_first hA τ hJ x)).trans ?_
    obtain ⟨hlo, hhi⟩ : gluingBlack.lo = 1 / 3 ∧ gluingBlack.hi = 5 / 3 := ⟨rfl, rfl⟩
    have hDm : ∀ t, -17 / 6 + 1 ≤ t → t ≤ -7 / 6 → D t = 2 * t := fun t h₁ h₂ => by
      have h := haff (t + 4) (by linarith) (by linarith)
      rw [hD.map_add_four] at h
      linarith
    let J' : Interval := ⟨gluingBlack.lo - 4, gluingBlack.hi - 4, by linarith [gluingBlack.lt]⟩
    have hJ' : J'.hi - J'.lo < 4 := by
      show gluingBlack.hi - 4 - (gluingBlack.lo - 4) < 4
      linarith
    let f : Interval.Emb (gluingBlack.halved (-2)) J' :=
      Interval.Emb.ofFun D hD.contDiff (fun t _ => (hD.deriv_pos t).ne') fun t ht => by
        obtain ⟨h₁, h₂⟩ : gluingBlack.lo / 2 + -2 ≤ t ∧ t ≤ gluingBlack.hi / 2 + -2 := ht
        rw [hDm t (by linarith) (by linarith)]
        exact ⟨show gluingBlack.lo - 4 ≤ 2 * t by linarith,
          show 2 * t ≤ gluingBlack.hi - 4 by linarith⟩
    refine (hV hJ.left_length hJ' f (fun _ => rfl) _).trans
      ((congrArg (C.act _ _) (A.map_comp f _ x)).symm.trans ?_)
    refine Eq.trans (C.act_map_eq_add_four hJ' isBlack_gluingBlack.separated.right_length _
      (Interval.Emb.id gluingBlack) (fun t => ?_) x).symm
      (congrArg (C.act gluingBlack _) (A.map_id _ x))
    show (t : ℝ) = D ((t : ℝ) / 2 + -2) + 4
    obtain ⟨h₁, h₂⟩ : gluingBlack.lo ≤ (t : ℝ) ∧ (t : ℝ) ≤ gluingBlack.hi := t.2
    rw [hDm _ (by linarith) (by linarith)]
    ring

/-- **The transport of the annulus.** A diffeomorphism `D`, equal to `t ↦ 2 t - 4` on
`[7/6, 17/6]`, and a unitary `W` between the gluings that takes the action of an arc on the first
space to that of its image under `D` and keeps operators on the second space. -/
theorem exists_annulusTransport {E₁ E₂ : BicolouredNet T trivial} {K : Sector E₁ E₂}
    (G : Sector.Gluing (hs.vacuumSector hA C) K)
    (G' : Sector.Gluing (counitSector hr hs tp hA C hu) K) :
    ∃ (D : ℝ → ℝ) (V : unitary (C.space →L[ℂ] C.space)) (J₀ : G'.std.space ≃ₗᵢ[ℂ] G.std.space)
      (W : G'.space ≃ₗᵢ[ℂ] G.space),
      IsCircleDiffeo D ∧ (∀ t, 7 / 6 ≤ t → t ≤ 17 / 6 → D t = 2 * t - 4) ∧ C.Implements V D ∧
      (∀ (η : G'.std.boundedVectors (counitSector hr hs tp hA C hu).firstBimodule)
        (ξ : G.std.boundedVectors (hs.vacuumSector hA C).firstBimodule) (x : K.space),
        (∀ v, ξ.1 (J₀ v) = (V : C.space →L[ℂ] C.space) (η.1 v)) →
          W (G'.product.tmul η x) = G.product.tmul ξ x) ∧
      (∀ {J J' : Interval} (hJ : J.hi - J.lo < 4) (hJ' : J'.hi - J'.lo < 4)
        (f : Interval.Emb J J'), (∀ t, (f t : ℝ) = D t) → ∀ x (S : G'.space →L[ℂ] G'.space),
          G'.ActsOnFirst (C.act J hJ x) S →
            G.ActsOnFirst (C.act J' hJ' (A.map f x)) (W.conjStarAlgEquiv S)) ∧
      ∀ (b : K.space →L[ℂ] K.space) (S : G'.space →L[ℂ] G'.space), G'.ActsOnSecond b S →
        G.ActsOnSecond b (W.conjStarAlgEquiv S) := by
  obtain ⟨D, hD, ε, hε, hG⟩ := IsCircleDiffeo.exists_affine_extension (p := 7 / 6) (q := 17 / 6)
    (P := -5 / 3) (a := 2) (by norm_num) (by norm_num) two_pos (by norm_num)
  have haff : ∀ t, 7 / 6 ≤ t → t ≤ 17 / 6 → D t = 2 * t - 4 := fun t h₁ h₂ => by
    rw [hG t (by linarith) (by linarith)]
    ring
  obtain ⟨V, hV⟩ := C.exists_implements hA hD
  have hVs : ∀ {a b : C.space →L[ℂ] C.space},
      (V : C.space →L[ℂ] C.space) * a * star (V : C.space →L[ℂ] C.space) = b →
        ∀ v, (V : C.space →L[ℂ] C.space) (a v) = b ((V : C.space →L[ℂ] C.space) v) :=
    fun {a b} h v => by
      rw [← h, ← mul_apply_eq_comp, ← mul_apply_eq_comp, mul_assoc,
        Unitary.star_mul_self_of_mem V.2, mul_one]
  obtain ⟨J₀, W, hW, hfirst, hsecond⟩ :=
    G.exists_transport G' (Unitary.linearIsometryEquiv V)
      fun y => hVs (conj_gluingBlack hA C hD haff hV _)
  exact ⟨D, V, J₀, W, hD, haff, hV, hW, fun {J J'} hJ hJ' f hf x S hS =>
    hfirst _ _ S (hVs (hV hJ hJ' f hf x)) hS, hsecond⟩

end Net.IsEvaluation

end ConformalNet
