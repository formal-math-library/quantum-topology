/-
The fusion of the evaluation with the coevaluation.
-/
import Canon.ConformalNet.Duality
import Canon.Lemmas.ConformalNet.Dual.Double
import Canon.Lemmas.ConformalNet.Dual.ScalarFusion

/-!
# The fusion of the evaluation with the coevaluation

The evaluation does not see a continuation on the black side, nor the coevaluation one on the
white side, so over the trivial net their fusion is their tensor product.

## Main results

* `ConformalNet.Net.IsEvaluation.exists_leftPart_iso`,
  `ConformalNet.Net.IsCoevaluation.exists_rightPart_iso`: the continuation is not seen.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

variable {A T : Net}

/-- The evaluation does not see a continuation on the black side. -/
theorem IsEvaluation.exists_leftPart_iso {τ : TensorProduct A A.reverse T}
    {r : BicolouredNet T trivial} (hr : IsEvaluation τ r) :
    ∃ ι : ∀ I, NormalStarAlgHom (r.alg I.leftPart).alg (r.alg I).alg,
      (∀ I, Function.Surjective (ι I)) ∧
        (∀ {I J : BiInterval} (f : BiInterval.Emb I J)
          (f' : BiInterval.Emb I.leftPart J.leftPart), BiInterval.IsLeftContinuation f f' →
            ∀ x, ι J (r.map f' x) = r.map f (ι I x)) ∧
        (∀ {J : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb J I)
          (g' : BiInterval.WhiteEmb J I.leftPart), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
            ∀ x, ι I (r.white g' x) = r.white g x) ∧
        ∀ x, ι BiInterval.standard x =
          r.map (BiInterval.Emb.incl (I := BiInterval.standard.leftPart)
            (J := BiInterval.standard) le_rfl
            (by norm_num [BiInterval.standard, BiInterval.leftPart])) x := by
  refine hr.elim fun e he => ?_
  obtain ⟨hb, hnat, hl, hrt⟩ := he
  choose σ hσ₁ hσ₂ using fun I => (e I).exists_inverse (hb I)
  have hσe : ∀ I x, σ I (e I x) = x := fun I x => congrArg (fun g => g x) (hσ₁ I)
  have heσ : ∀ I y, e I (σ I y) = y := fun I y => congrArg (fun g => g y) (hσ₂ I)
  let ι : ∀ I, NormalStarAlgHom (r.alg I.leftPart).alg (r.alg I).alg := fun I =>
    (σ I).comp (e I.leftPart)
  have hι : ∀ I x, e I (ι I x) = e I.leftPart x := fun I x => heσ I _
  refine ⟨ι, fun I y => ⟨σ I.leftPart (e I y), ?_⟩, fun {I J} f f' hf x => ?_,
    fun {K I} g g' hg z => ?_, fun x => ?_⟩
  · exact (congrArg (σ I) (heσ I.leftPart _)).trans (hσe I y)
  · refine (hb J).1 ?_
    show e J (ι J (r.map f' x)) = e J (r.map f (ι I x))
    rw [hι, hnat f' f'.whiteDouble (BiInterval.Emb.isWhiteDouble_whiteDouble f'),
      hnat f f.whiteDouble (BiInterval.Emb.isWhiteDouble_whiteDouble f), hι]
    have hd : (f'.whiteDouble : BiInterval.Emb I.mirrorWhite J.mirrorWhite) = f.whiteDouble :=
      BiInterval.Emb.eq_whiteDouble (f := f) fun u v hu => by
        have hu' : (u : ℝ) ∈ I.leftPart.toInterval.carrier :=
          ⟨u.2.1, hu.trans (by norm_num [BiInterval.leftPart])⟩
        have h' := (hf ⟨_, hu'⟩).2 u rfl hu
        exact ⟨fun e₁ => ((BiInterval.Emb.isWhiteDouble_whiteDouble f' ⟨_, hu'⟩ v hu).1 e₁).trans
            h',
          fun e₁ => ((BiInterval.Emb.isWhiteDouble_whiteDouble f' ⟨_, hu'⟩ v hu).2 e₁).trans
            (congrArg Neg.neg h')⟩
    exact congrArg (fun G : BiInterval.Emb I.mirrorWhite J.mirrorWhite =>
      (BicolouredNet.identity A).map G (e I.leftPart x)) hd
  · refine LinearMap.congr_fun (τ.hom_ext
      (Φ := (ι I).toLinear ∘ₗ r.white g')
      (Ψ := r.white g) ((IsOrientedHom.of_hom (ι I)).comp (r.white_oriented g') ?_)
      (r.white_oriented g) (fun w x hw => (hb I).1 ?_) fun w y hw => (hb I).1 ?_) z
    · have h : g'.IsPreserving ↔ g.IsPreserving := by
        show (g'.toEmb.IsPreserving ↔ _) ↔ (g.toEmb.IsPreserving ↔ _)
        rw [show g'.toEmb.IsPreserving ↔ g.toEmb.IsPreserving from
          ⟨fun h a b hab => show (g.toFun a : ℝ) < g.toFun b from hg a ▸ hg b ▸ h hab,
            fun h a b hab => show (g'.toFun a : ℝ) < g'.toFun b from
              (hg a).symm ▸ (hg b).symm ▸ h hab⟩]
        rfl
      exact ⟨fun hp => iff_of_true True.intro (h.2 hp), fun hp => h.1 (hp.1 True.intro)⟩
    · show e I (ι I (r.white g' w)) = e I (r.white g w)
      rw [hι, hl g' (BiInterval.whiteInPlace g') (fun _ => rfl) w x hw,
        hl g (BiInterval.whiteInPlace g) (fun _ => rfl) w x hw]
      exact congrArg (fun G : BiInterval.WhiteEmb K I.mirrorWhite =>
        (BicolouredNet.identity A).white G x)
        (BiInterval.WhiteEmb.ext (funext fun u => Subtype.ext (hg u)))
    · show e I (ι I (r.white g' w)) = e I (r.white g w)
      rw [hι, hrt g' (BiInterval.whiteMirror g') (fun _ => rfl) w y hw,
        hrt g (BiInterval.whiteMirror g) (fun _ => rfl) w y hw]
      exact congrArg (fun G : BiInterval.BlackEmb K.reverse I.mirrorWhite =>
        (BicolouredNet.identity A).black G y)
        (BiInterval.BlackEmb.ext (funext fun u => Subtype.ext (congrArg Neg.neg (hg _))))
  · refine (hb _).1 ?_
    show e _ (ι _ x) = e _ (r.map _ x)
    rw [hι, hnat (BiInterval.Emb.incl (I := BiInterval.standard.leftPart)
        (J := BiInterval.standard) le_rfl (by norm_num [BiInterval.standard, BiInterval.leftPart]))
      (BiInterval.Emb.id BiInterval.standard.leftPart.mirrorWhite)
      (fun u v hu => ⟨fun h => h, fun h => h⟩)]
    exact ((BicolouredNet.identity A).map_id _ _).symm

/-- The coevaluation does not see a continuation on the white side. -/
theorem IsCoevaluation.exists_rightPart_iso {τ : TensorProduct A.reverse A T}
    {s : BicolouredNet trivial T} (hs : IsCoevaluation τ s) :
    ∃ κ : ∀ I, NormalStarAlgHom (s.alg I.rightPart).alg (s.alg I).alg,
      (∀ I, Function.Surjective (κ I)) ∧
        (∀ {I J : BiInterval} (f : BiInterval.Emb I J)
          (f' : BiInterval.Emb I.rightPart J.rightPart), BiInterval.IsRightContinuation f f' →
            ∀ x, κ J (s.map f' x) = s.map f (κ I x)) ∧
        (∀ {J : Interval} {I : BiInterval} (g : BiInterval.BlackEmb J I)
          (g' : BiInterval.BlackEmb J I.rightPart), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
            ∀ x, κ I (s.black g' x) = s.black g x) ∧
        ∀ x, κ BiInterval.standard x =
          s.map (BiInterval.Emb.incl (I := BiInterval.standard.rightPart)
            (J := BiInterval.standard)
            (by norm_num [BiInterval.standard, BiInterval.rightPart]) le_rfl) x := by
  refine hs.elim fun e he => ?_
  obtain ⟨hb, hnat, hl, hrt⟩ := he
  choose σ hσ₁ hσ₂ using fun I => (e I).exists_inverse (hb I)
  have hσe : ∀ I x, σ I (e I x) = x := fun I x => congrArg (fun g => g x) (hσ₁ I)
  have heσ : ∀ I y, e I (σ I y) = y := fun I y => congrArg (fun g => g y) (hσ₂ I)
  let κ : ∀ I, NormalStarAlgHom (s.alg I.rightPart).alg (s.alg I).alg := fun I =>
    (σ I).comp (e I.rightPart)
  have hκ : ∀ I x, e I (κ I x) = e I.rightPart x := fun I x => heσ I _
  refine ⟨κ, fun I y => ⟨σ I.rightPart (e I y), ?_⟩, fun {I J} f f' hf x => ?_,
    fun {K I} g g' hg z => ?_, fun x => ?_⟩
  · exact (congrArg (σ I) (heσ I.rightPart _)).trans (hσe I y)
  · refine (hb J).1 ?_
    show e J (κ J (s.map f' x)) = e J (s.map f (κ I x))
    rw [hκ, hnat f' f'.blackDouble (BiInterval.Emb.isBlackDouble_blackDouble f'),
      hnat f f.blackDouble (BiInterval.Emb.isBlackDouble_blackDouble f), hκ]
    have hd : (f'.blackDouble : BiInterval.Emb I.mirrorBlack J.mirrorBlack) = f.blackDouble :=
      BiInterval.Emb.eq_blackDouble (f := f) fun u v hu => by
        have hu' : (u : ℝ) ∈ I.rightPart.toInterval.carrier :=
          ⟨le_trans (by norm_num [BiInterval.rightPart]) hu, u.2.2⟩
        have h' := (hf ⟨_, hu'⟩).2 u rfl hu
        exact ⟨fun e₁ => ((BiInterval.Emb.isBlackDouble_blackDouble f' ⟨_, hu'⟩ v hu).1 e₁).trans
            h',
          fun e₁ => ((BiInterval.Emb.isBlackDouble_blackDouble f' ⟨_, hu'⟩ v hu).2 e₁).trans
            (congrArg Neg.neg h')⟩
    exact congrArg (fun G : BiInterval.Emb I.mirrorBlack J.mirrorBlack =>
      (BicolouredNet.identity A).map G (e I.rightPart x)) hd
  · refine LinearMap.congr_fun (τ.hom_ext
      (Φ := (κ I).toLinear ∘ₗ s.black g')
      (Ψ := s.black g) ((IsOrientedHom.of_hom (κ I)).comp (s.black_oriented g') ?_)
      (s.black_oriented g) (fun w x hw => (hb I).1 ?_) fun w y hw => (hb I).1 ?_) z
    · have h : g'.IsPreserving ↔ g.IsPreserving := by
        show (g'.toEmb.IsPreserving ↔ _) ↔ (g.toEmb.IsPreserving ↔ _)
        rw [show g'.toEmb.IsPreserving ↔ g.toEmb.IsPreserving from
          ⟨fun h a b hab => show (g.toFun a : ℝ) < g.toFun b from hg a ▸ hg b ▸ h hab,
            fun h a b hab => show (g'.toFun a : ℝ) < g'.toFun b from
              (hg a).symm ▸ (hg b).symm ▸ h hab⟩]
        rfl
      exact ⟨fun hp => iff_of_true True.intro (h.2 hp), fun hp => h.1 (hp.1 True.intro)⟩
    · show e I (κ I (s.black g' w)) = e I (s.black g w)
      rw [hκ, hl g' (BiInterval.blackMirror g') (fun _ => rfl) w x hw,
        hl g (BiInterval.blackMirror g) (fun _ => rfl) w x hw]
      exact congrArg (fun G : BiInterval.WhiteEmb K.reverse I.mirrorBlack =>
        (BicolouredNet.identity A).white G x)
        (BiInterval.WhiteEmb.ext (funext fun u => Subtype.ext (congrArg Neg.neg (hg _))))
    · show e I (κ I (s.black g' w)) = e I (s.black g w)
      rw [hκ, hrt g' (BiInterval.blackInPlace g') (fun _ => rfl) w y hw,
        hrt g (BiInterval.blackInPlace g) (fun _ => rfl) w y hw]
      exact congrArg (fun G : BiInterval.BlackEmb K I.mirrorBlack =>
        (BicolouredNet.identity A).black G y)
        (BiInterval.BlackEmb.ext (funext fun u => Subtype.ext (hg u)))
  · refine (hb _).1 ?_
    show e _ (κ _ x) = e _ (s.map _ x)
    rw [hκ, hnat (BiInterval.Emb.incl (I := BiInterval.standard.rightPart)
        (J := BiInterval.standard) (by norm_num [BiInterval.standard, BiInterval.rightPart]) le_rfl)
      (BiInterval.Emb.id BiInterval.standard.rightPart.mirrorBlack)
      (fun u v hu => ⟨fun h => h, fun h => h⟩)]
    exact ((BicolouredNet.identity A).map_id _ _).symm

end Net

end ConformalNet
