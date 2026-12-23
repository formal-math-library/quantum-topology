/-
A comparison at a tidy joint gives one at the marked interval of a gluing pattern.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.JoiningIso
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.SteadyJoin

/-!
# From a tidy joint to the marked interval

A comparison of an action with joining at a joint which is joined to the marked interval of a
gluing pattern through tidy joints gives a comparison at the marked interval with the same action
of the unit, and the same associativity at the distinguished object for isotopies through steady
pairs.

* `FactorizationHomology.Bridge.exists_joinCoconeIso_of_isTidy`.
-/

universe w v u vE uE

open CategoryTheory MonoidalCategory Topology

noncomputable section

namespace FactorizationHomology.Bridge

open Canon (BalancedBraided DiscValue DiscEmbeddings DiscConfiguration MarkedInterval DiscJoining)

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E] {n : ℕ} {Q : Canon.GluingPattern n}
  [LocallyCompactSpace Q.Surface]

/-- The joint of a marked interval joins as the marked interval does. -/
theorem toDiscJoining_ofMarked {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    {o : Canon.SurfaceOrientation S} (I : MarkedInterval o) :
    (Joint.ofMarked I).toDiscJoining = I.toJoining := by
  have h : (Joint.ofMarked I).toDiscJoining.join = I.toJoining.join :=
    funext fun r => ContinuousMap.ext fun e => Joint.joinMap_ofMarked I e
  simp only [Joint.toDiscJoining] at h ⊢
  congr 1

/-- A comparison at a joint, moved through tidy joints to the marked interval of the pattern. -/
theorem exists_joinCoconeIso_of_isTidy {σ : Canon.DiscCocone k A E Q.orientation} {F : A ⥤ E ⥤ E}
    {J : Joint Q.orientation} (Γ : Path J (Joint.ofMarked Q.markedInterval))
    (hΓ : ∀ t, IsTidy Q (Γ t)) (T : JoiningIso J.toDiscJoining σ F)
    (γ : Path ((DiscConfiguration.pair 0).precomp J.toDiscJoining.disc)
      ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
        (J.toDiscJoining.join 1 J.toDiscJoining.disc)))
    (hγ : ∀ t, IsSteady Q (γ t)) :
    ∃ T' : MarkedInterval.JoinCoconeIso Q.markedInterval σ F,
      T'.unitIso = T.unitIso ∧ ∀ a b, T'.tensorIso a b = T.tensorIso γ a b := by
  let L : unitInterval → DiscJoining Q.orientation Q.orientation := fun t => (Γ t).toDiscJoining
  have hL : ∀ r, Continuous fun q : unitInterval × DiscEmbeddings Q.orientation r =>
      (L q.1).join r q.2 := fun r =>
    (Joint.joinMap r).continuous.comp
      ((Γ.continuous.comp continuous_fst).prodMk continuous_snd)
  have e₀ : L 0 = J.toDiscJoining := congrArg Joint.toDiscJoining Γ.source
  have e₁ : L 1 = Q.markedInterval.toJoining :=
    (congrArg Joint.toDiscJoining Γ.target).trans (toDiscJoining_ofMarked _)
  have key : ∀ {J' : DiscJoining Q.orientation Q.orientation} (h₀ : L 0 = J')
      (T : JoiningIso J' σ F)
      (γ : Path ((DiscConfiguration.pair 0).precomp J'.disc)
        ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp (J'.join 1 J'.disc))),
      (∀ t, IsSteady Q (γ t)) → ∀ {K : DiscJoining Q.orientation Q.orientation} (h₁ : L 1 = K)
        (γ' : Path ((DiscConfiguration.pair 0).precomp K.disc)
          ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp (K.join 1 K.disc))),
        (∀ t, IsSteady Q (γ' t)) →
        ∃ T' : JoiningIso K σ F,
          T'.unitIso = T.unitIso ∧ ∀ a b, T'.tensorIso γ' a b = T.tensorIso γ a b := by
    intro J' h₀ T γ hγ K h₁ γ' hγ'
    subst h₀ h₁
    refine ⟨T.moved L hL, JoiningIso.moved_unitIso L hL T, fun a b =>
      JoiningIso.moved_tensorIso L hL T γ γ' ?_ a b⟩
    refine homotopic_of_isSteady Q _ _ (Canon.forall_path_trans (Q := IsSteady Q) _ _ (fun t => ?_) hγ')
      (Canon.forall_path_trans (Q := IsSteady Q) _ _ hγ fun t => ?_)
    · exact isSteady_precomp_pair (hΓ t).1
    · exact isSteady_joinMap_disc (hΓ t)
  obtain ⟨T', hu, ht⟩ := key e₀ T γ hγ e₁ Q.markedInterval.motion
    (isSteady_markedInterval_motion Q)
  exact ⟨T'.toJoinCoconeIso, hu, ht⟩

end FactorizationHomology.Bridge
