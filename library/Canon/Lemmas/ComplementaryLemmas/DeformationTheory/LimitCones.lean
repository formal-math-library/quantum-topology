import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.AffineLimits
import Canon.Lemmas.InfinityCat.PairingDescent

/-!
# Limit cones and locality

A limit cone of a quasicategory is final among the cones over its diagram, so a functor to spaces
that is corepresented by an object takes it to a limit: its left fibration is local along the base
of the cone.  Every other cone over the diagram has a map to the limit cone, and it is taken to a
limit exactly when the left fibration is local along the map of apexes.

## Main results

* `ComplementaryLemmas.DeformationTheory.isLocalAlong_base_of_isFinalCone`: corepresented functors take
  limit cones to limits.
* `ComplementaryLemmas.DeformationTheory.exists_edge_forall_isLocalAlong_iff`: the comparison of a cone
  with a limit cone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits InfinityCat

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

variable {B E K L : SSet.{u}} {W : Over B}

/-- **A limit cone is final over its diagram**, also when the diagram varies. -/
theorem isFinalOver_pre_base [Quasicategory E] (c : cylinderCone L ⟶ E)
    (hc : IsFinalCone (pushout.inr _ _ ≫ c) (c.app _ (cylinderCone.apex L))) :
    IsFinalOver ((pre (cylinderCone.base L)).app E) (homVertexEquiv _ E c) := by
  intro n σ τ hστ hlast
  let Z : SSet.{u} := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
  let q : L ⊗ Δ[1] ⟶ cylinderCone L := pushout.inr _ _
  let p : Δ[0] ⟶ cylinderCone L := pushout.inl _ _
  have sq := fun T => cylinderCone.isPushout_whiskerRight L T
  let apexOf : ∀ T : SSet.{u}, T ⟶ cylinderCone L ⊗ T := fun T =>
    lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫ p ▷ T
  have hq : ∀ T : SSet.{u}, (ι₀ : L ⊗ T ⟶ _) ≫ cylinderSwap L T ≫ q ▷ T = snd L T ≫ apexOf T := by
    intro T
    have e : (ι₀ : L ⊗ T ⟶ (L ⊗ T) ⊗ Δ[1]) ≫ cylinderSwap L T = (ι₀ : L ⟶ L ⊗ Δ[1]) ▷ T := by
      ext d ⟨l, t⟩ <;> rfl
    rw [reassoc_of% e, ← (sq T).w]
    rfl
  obtain ⟨g, hg, hge⟩ := relativeLimitCones.exists_hom (p := terminal.from E)
    (cylinderSwap L Z ≫ q ▷ Z ≫ uncurry σ) (apexOf Z ≫ uncurry σ)
    (by rw [reassoc_of% (hq Z)]) (terminal.hom_ext _ _)
  obtain ⟨t, ht, -⟩ := relativeDiagrams.exists_hom (p := terminal.from E) (L := L)
    (uncurry τ) (terminal.from _) (terminal.hom_ext _ _)
  let last : Z _⦋0⦌ := boundaryVertex n (Fin.last _)
  have hσ : lift (𝟙 _) (SSet.const last) ≫ uncurry σ = c := by
    rw [← homVertexEquiv_symm_app, hlast, Equiv.symm_apply_apply]
  have hz := relativeLimitCones.isFinalOver_toDiagrams_terminalFrom (z := g.app _ last) (by
    have h₁ : relativeLimitCones.coneAt (g.app _ last) = q ≫ c := by
      rw [relativeLimitCones.coneAt_app, hg, ← hσ]
      rfl
    have h₂ : relativeLimitCones.apexAt (g.app _ last) = c.app _ (cylinderCone.apex L) := by
      refine (congrArg (fun φ => φ.app _ last) hge).trans ?_
      rw [← hσ]
      refine congrArg ((uncurry σ).app _) (Prod.ext (congrArg (p.app _) ?_) ?_)
      · exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      · exact (InfinityCat.const_app_vertex _ _).symm
    rw [h₁, h₂]
    exact hc)
  have hi₀ : ∀ T : SSet.{u}, (ι₀ : L ⟶ L ⊗ Δ[1]) ▷ T ≫ cylinderSwapInv L T = ι₀ := fun T => by
    ext d ⟨l, t⟩ <;> rfl
  have hi₁ : ∀ T : SSet.{u}, (ι₁ : L ⟶ L ⊗ Δ[1]) ▷ T ≫ cylinderSwapInv L T = ι₁ := fun T => by
    ext d ⟨l, t⟩ <;> rfl
  obtain ⟨l, hl, hlt⟩ := hz n g t (relativeDiagrams.hom_ext (by
    have e : (ι₁ : L ⊗ Z ⟶ (L ⊗ Z) ⊗ Δ[1]) ≫ cylinderSwap L Z = (ι₁ : L ⟶ L ⊗ Δ[1]) ▷ Z := by
      ext d ⟨l, t⟩ <;> rfl
    rw [relativeLimitCones.diagram_comp_toDiagrams, hg, relativeDiagrams.diagram_natural, ht,
      reassoc_of% e, ← comp_whiskerRight_assoc, ← uncurry_pre_app, hστ, uncurry_natural_left])
    (terminal.hom_ext _ _)) rfl
  have hF : stdSimplex.isTerminalObj₀.from L ▷ Δ[n + 1] ≫ snd _ _ ≫ relativeLimitCones.apex l =
      (ι₀ : L ⟶ L ⊗ Δ[1]) ▷ Δ[n + 1] ≫ cylinderSwapInv L _ ≫ relativeLimitCones.cone l := by
    rw [reassoc_of% (hi₀ Δ[n + 1]), whiskerRight_snd_assoc]
    exact (relativeLimitCones.ι₀_cone l).symm
  let F := (sq Δ[n + 1]).desc _ _ hF
  have hF₀ : p ▷ Δ[n + 1] ≫ F = snd _ _ ≫ relativeLimitCones.apex l := (sq _).inl_desc _ _ _
  have hF₁ : q ▷ Δ[n + 1] ≫ F = cylinderSwapInv L _ ≫ relativeLimitCones.cone l :=
    (sq _).inr_desc _ _ _
  refine ⟨curry F, uncurry_injective ?_, uncurry_injective ?_⟩
  · rw [uncurry_natural_left, uncurry_curry]
    refine (sq Z).hom_ext ?_ ?_
    · rw [← whisker_exchange_assoc, hF₀, whiskerLeft_snd_assoc]
      have e : ∂Δ[n + 1].ι ≫ relativeLimitCones.apex l = apexOf Z ≫ uncurry σ := by
        rw [← hge, ← hl]
        exact (Category.assoc _ _ _).symm
      have e' : snd Δ[0] Z ≫ apexOf Z = p ▷ Z := by
        refine Eq.trans ?_ (Category.id_comp _)
        rw [← Category.assoc]
        exact congrArg (· ≫ p ▷ Z) (CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl)
      rw [e, reassoc_of% e']
    · have e : (L ⊗ Δ[1]) ◁ ∂Δ[n + 1].ι ≫ cylinderSwapInv L Δ[n + 1] =
          cylinderSwapInv L Z ≫ (L ◁ ∂Δ[n + 1].ι) ▷ Δ[1] := rfl
      rw [← whisker_exchange_assoc, hF₁, reassoc_of% e, ← relativeLimitCones.cone_natural, hl, hg,
        reassoc_of% (cylinderSwapInv_cylinderSwap L Z)]
  · rw [uncurry_pre_app, uncurry_curry, comp_whiskerRight, Category.assoc, hF₁,
      reassoc_of% (hi₁ Δ[n + 1])]
    refine (relativeLimitCones.diagram_comp_toDiagrams l).symm.trans ?_
    rw [hlt, ht]

/-- Being final over the restriction along a map does not change when an isomorphism is put before
the map. -/
theorem isFinalOver_of_iso {L' : SSet.{u}} (i : L' ⟶ K) (j : L ⟶ L') [IsIso j]
    {z : ((ihom K).obj B) _⦋0⦌} (hs : IsFinalOver ((pre (j ≫ i)).app B) z) :
    IsFinalOver ((pre i).app B) z := fun n σ τ hστ hσ => by
  have e : (pre (j ≫ i)).app B = (pre i).app B ≫ (pre j).app B :=
    congrArg (fun t => t.app B) (MonoidalClosed.pre_map j i)
  obtain ⟨l, hl, hlτ⟩ := hs n σ (τ ≫ (pre j).app B)
    (by rw [e, reassoc_of% hστ]) hσ
  refine ⟨l, hl, uncurry_injective ?_⟩
  rw [← cancel_epi (j ▷ Δ[n + 1]), ← uncurry_pre_app, ← uncurry_pre_app, Category.assoc, ← e, hlτ]

/-- Corepresented functors preserve limits, for diagrams restricted along a monomorphism. -/
theorem isLocalAlong_of_isFinalOver_pre (i : L ⟶ K) [Mono i] (s : K ⟶ B)
    (hs : IsFinalOver ((pre i).app B) (homVertexEquiv K B s)) (hW : leftFibrations W.hom)
    {o : W.left _⦋0⦌} (ho : IsStronglyInitial o) :
    IsLocalAlong (Over.homMk i rfl : Over.mk (i ≫ s) ⟶ Over.mk s) W := by
  let J : Over.mk (i ≫ s) ⟶ Over.mk ((Subcomplex.range i).ι ≫ s) :=
    Over.homMk (Subcomplex.toRange i)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) (Subcomplex.toRange_ι i)))
  have : IsIso J := by
    have : IsIso ((Over.forget B).map J) := inferInstanceAs (IsIso (Subcomplex.toRange i))
    exact isIso_of_reflects_iso J (Over.forget B)
  let I : Over.mk ((Subcomplex.range i).ι ≫ s) ⟶ Over.mk s := Over.homMk (Subcomplex.range i).ι rfl
  have e : (Over.homMk i rfl : Over.mk (i ≫ s) ⟶ Over.mk s) = J ≫ I :=
    Over.OverMorphism.ext (Subcomplex.toRange_ι i).symm
  rw [e]
  exact IsLocalAlong.comp (isLocalAlong_of_isIso hW J)
    (isLocalAlong_of_isFinalOver (Subcomplex.range i) s
      (isFinalOver_of_iso _ (Subcomplex.toRange i) hs) hW ho)

/-- **Corepresented functors take limit cones to limits.** -/
theorem isLocalAlong_base_of_isFinalCone [Quasicategory E] (c : cylinderCone L ⟶ E)
    (hc : IsFinalCone (pushout.inr _ _ ≫ c) (c.app _ (cylinderCone.apex L))) {W : Over E}
    (hW : leftFibrations W.hom) {o : W.left _⦋0⦌} (ho : IsStronglyInitial o) :
    IsLocalAlong (Over.homMk (cylinderCone.base L) rfl :
      Over.mk (cylinderCone.base L ≫ c) ⟶ Over.mk c) W :=
  have : Mono (cylinderCone.base L) := mono_ι₁_inr _
  isLocalAlong_of_isFinalOver_pre _ c (isFinalOver_pre_base c hc) hW ho

/-- A diagram that is final over its restriction along `i` receives a homotopy, constant along `i`,
from every diagram with the same restriction. -/
theorem exists_homotopy_of_isFinalOver_pre (i : L ⟶ K) {s₀ s₁ : K ⟶ B}
    (h : i ≫ s₀ = i ≫ s₁) (hs : IsFinalOver ((pre i).app B) (homVertexEquiv K B s₁)) :
    ∃ Φ : K ⊗ Δ[1] ⟶ B, ι₀ ≫ Φ = s₀ ∧ ι₁ ≫ Φ = s₁ ∧ i ▷ Δ[1] ≫ Φ = fst _ _ ≫ i ≫ s₁ := by
  have hpre : ∀ s : K ⟶ B, ((pre i).app B).app _ (homVertexEquiv K B s) =
      homVertexEquiv L B (i ≫ s) := fun _ => rfl
  obtain ⟨g, hg⟩ := hs.exists_edge_over (y := homVertexEquiv K B s₀) (by rw [hpre, hpre, h])
  refine ⟨uncurry (SSet.yonedaEquiv.symm g.edge), ?_, ?_, ?_⟩
  · rw [ι₀, ← homVertexEquiv_symm_app, yonedaEquiv_symm_app_zero, g.src_eq, Equiv.symm_apply_apply]
  · rw [ι₁, ← homVertexEquiv_symm_app, yonedaEquiv_symm_app_one, g.tgt_eq, Equiv.symm_apply_apply]
  · have e : SSet.yonedaEquiv.symm g.edge ≫ (pre i).app B =
        SSet.const (homVertexEquiv L B (i ≫ s₁)) :=
      SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        ((congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans hg))
    rw [← uncurry_pre_app, e]
    rfl

/-- Let a homotopy of diagrams be constant on `L`, and let restriction to `L` be an equivalence on
the sections of `W` over its end.  Then it is one over its start exactly when `W` is local along
the end of the edge of the initial vertex. -/
theorem isLocalAlong_iff_of_homotopy (hW : leftFibrations W.hom) (i : L ⟶ K) {v : Δ[0] ⟶ K}
    (hv : leftAnodyne v) (Φ : K ⊗ Δ[1] ⟶ B) {s₀ s₁ : K ⟶ B} (h₀ : ι₀ ≫ Φ = s₀) (h₁ : ι₁ ≫ Φ = s₁)
    {d : L ⟶ B} (hd : i ▷ Δ[1] ≫ Φ = fst _ _ ≫ d) (hd₀ : i ≫ s₀ = d) (hd₁ : i ≫ s₁ = d)
    (h : IsLocalAlong (Over.homMk i hd₁ : Over.mk d ⟶ Over.mk s₁) W) :
    IsLocalAlong (Over.homMk i hd₀ : Over.mk d ⟶ Over.mk s₀) W ↔
      IsLocalAlong (Over.homMk ι₁ rfl : Over.mk (ι₁ ≫ v ▷ Δ[1] ≫ Φ) ⟶ Over.mk (v ▷ Δ[1] ≫ Φ))
        W := by
  let D : Over B := Over.mk (fst L Δ[1] ≫ d)
  let a₀ : Over.mk d ⟶ D := Over.homMk ι₀ (ι₀_fst_assoc _ _)
  let a₁ : Over.mk d ⟶ D := Over.homMk ι₁ (ι₁_fst_assoc _ _)
  let r : D ⟶ Over.mk d := Over.homMk (fst _ _) rfl
  let g : D ⟶ Over.mk Φ := Over.homMk (i ▷ Δ[1]) hd
  let b₀ : Over.mk s₀ ⟶ Over.mk Φ := Over.homMk ι₀ h₀
  let b₁ : Over.mk s₁ ⟶ Over.mk Φ := Over.homMk ι₁ h₁
  let m : Over.mk (v ▷ Δ[1] ≫ Φ) ⟶ Over.mk Φ := Over.homMk (v ▷ Δ[1]) rfl
  let p₁ : Over.mk (ι₁ ≫ v ▷ Δ[1] ≫ Φ) ⟶ Over.mk s₁ := Over.homMk v (by
    rw [← h₁]; exact (ι₁_comp_assoc _ _).symm)
  have ha₀ : IsLocalAlong a₀ W := isLocalAlong_of_leftAnodyne a₀ (leftAnodyne_ι₀ L) hW
  have hb₀ : IsLocalAlong b₀ W := isLocalAlong_of_leftAnodyne b₀ (leftAnodyne_ι₀ K) hW
  have hm : IsLocalAlong m W := by
    let e₀ : Over.mk (ι₀ ≫ v ▷ Δ[1] ≫ Φ) ⟶ Over.mk (v ▷ Δ[1] ≫ Φ) := Over.homMk ι₀ rfl
    let p₀ : Over.mk (ι₀ ≫ v ▷ Δ[1] ≫ Φ) ⟶ Over.mk s₀ := Over.homMk v (by
      rw [← h₀]; exact (ι₀_comp_assoc _ _).symm)
    refine IsLocalAlong.of_comp_left (g := e₀)
      (isLocalAlong_of_leftAnodyne e₀ (leftAnodyne_ι₀ _) hW) ?_
    rw [show e₀ ≫ m = p₀ ≫ b₀ from Over.OverMorphism.ext (ι₀_comp _)]
    exact (isLocalAlong_of_leftAnodyne p₀ hv hW).comp hb₀
  have hp : IsLocalAlong p₁ W := isLocalAlong_of_leftAnodyne p₁ hv hW
  have hid : IsLocalAlong (𝟙 (Over.mk d)) W := isLocalAlong_of_isIso hW _
  have hr : IsLocalAlong r W := ha₀.of_comp_left (by
    rwa [show a₀ ≫ r = 𝟙 _ from Over.OverMorphism.ext (ι₀_fst _)])
  have ha₁ : IsLocalAlong a₁ W := hr.of_comp_right (by
    rwa [show a₁ ≫ r = 𝟙 _ from Over.OverMorphism.ext (ι₁_fst _)])
  let i₀ : Over.mk d ⟶ Over.mk s₀ := Over.homMk i hd₀
  let i₁ : Over.mk d ⟶ Over.mk s₁ := Over.homMk i hd₁
  let e₁ : Over.mk (ι₁ ≫ v ▷ Δ[1] ≫ Φ) ⟶ Over.mk (v ▷ Δ[1] ≫ Φ) := Over.homMk ι₁ rfl
  have s : a₀ ≫ g = i₀ ≫ b₀ := Over.OverMorphism.ext (ι₀_comp _)
  have s' : a₁ ≫ g = i₁ ≫ b₁ := Over.OverMorphism.ext (ι₁_comp _)
  have s'' : e₁ ≫ m = p₁ ≫ b₁ := Over.OverMorphism.ext (ι₁_comp _)
  refine ⟨fun h' => hm.of_comp_right ?_, fun h' => hb₀.of_comp_right ?_⟩
  · rw [s'']
    refine hp.comp (IsLocalAlong.of_comp_left h ?_)
    rw [← s']
    exact ha₁.comp (ha₀.of_comp_left (s.symm ▸ h'.comp hb₀))
  · rw [← s]
    refine ha₀.comp (ha₁.of_comp_left ?_)
    rw [s']
    exact IsLocalAlong.comp h (hp.of_comp_left (s'' ▸ h'.comp hm))

/-- A left fibration is local along a map between simplicial sets with initial vertices that takes
the one vertex to the other. -/
theorem isLocalAlong_of_leftAnodyne_comp {K' : SSet.{u}} {v : Δ[0] ⟶ K} (hv : leftAnodyne v)
    (r : K ⟶ K') (hr : leftAnodyne (v ≫ r)) (T : K' ⟶ B) (hW : leftFibrations W.hom) :
    IsLocalAlong (Over.homMk r rfl : Over.mk (r ≫ T) ⟶ Over.mk T) W := by
  let ν : Over.mk (v ≫ r ≫ T) ⟶ Over.mk (r ≫ T) := Over.homMk v rfl
  let ρ : Over.mk (r ≫ T) ⟶ Over.mk T := Over.homMk r rfl
  exact IsLocalAlong.of_comp_left (isLocalAlong_of_leftAnodyne ν hv hW)
    (isLocalAlong_of_leftAnodyne (ν ≫ ρ) hr hW)

/-- The interval as a cylinder over the point. -/
abbrev intervalToCylinder : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] :=
  lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)

/-- Locality along the end of an edge, read on the cylinder over the point. -/
theorem isLocalAlong_ι₁_iff (hW : leftFibrations W.hom) (ψ : Δ[0] ⊗ Δ[1] ⟶ B) :
    IsLocalAlong (Over.homMk ι₁ rfl : Over.mk (ι₁ ≫ ψ) ⟶ Over.mk ψ) W ↔
      IsLocalAlong (Over.homMk (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1)) rfl :
        Over.mk (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1) ≫ intervalToCylinder ≫ ψ) ⟶
          Over.mk (intervalToCylinder ≫ ψ)) W := by
  let ε : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1)
  have hε : ε ≫ intervalToCylinder = ι₁ := CartesianMonoidalCategory.hom_ext _ _
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv.apply_symm_apply _).trans
      (yonedaEquiv_const _).symm))
  let J : Over.mk (intervalToCylinder ≫ ψ) ⟶ Over.mk ψ := Over.homMk intervalToCylinder rfl
  have hJ : IsIso J := by
    have : IsIso ((Over.forget B).map J) := ⟨snd _ _, rfl,
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl⟩
    exact isIso_of_reflects_iso J (Over.forget B)
  let P : Over.mk (ε ≫ intervalToCylinder ≫ ψ) ⟶ Over.mk (ι₁ ≫ ψ) := Over.homMk (𝟙 _)
    ((Category.id_comp _).trans ((congrArg (· ≫ ψ) hε).symm.trans (Category.assoc _ _ _)))
  have hP : IsIso P := by
    have : IsIso ((Over.forget B).map P) := inferInstanceAs (IsIso (𝟙 Δ[0]))
    exact isIso_of_reflects_iso P (Over.forget B)
  have e : P ≫ (Over.homMk ι₁ rfl : Over.mk (ι₁ ≫ ψ) ⟶ Over.mk ψ) =
      (Over.homMk ε rfl : Over.mk (ε ≫ intervalToCylinder ≫ ψ) ⟶
        Over.mk (intervalToCylinder ≫ ψ)) ≫ J :=
    Over.OverMorphism.ext ((Category.id_comp _).trans hε.symm)
  refine ⟨fun h => IsLocalAlong.of_comp_right (isLocalAlong_of_isIso hW J) ?_,
    fun h => IsLocalAlong.of_comp_left (isLocalAlong_of_isIso hW P) ?_⟩
  · exact e ▸ (isLocalAlong_of_isIso hW P).comp h
  · exact e ▸ h.comp (isLocalAlong_of_isIso hW J)

/-- **The comparison with a limit cone.** The apex of a cone over a diagram with a limit has an edge
to the limit.  A functor to spaces that is corepresented by an object takes the cone to a limit
exactly when it takes this edge to an equivalence. -/
theorem exists_edge_forall_isLocalAlong_iff [Quasicategory E] {j : L ⟶ K}
    {r : cylinderCone L ⟶ K} (hr : cylinderCone.base L ≫ r = j)
    (hr' : leftAnodyne (pushout.inl _ _ ≫ r : Δ[0] ⟶ K)) (T : K ⟶ E) {c : L ⊗ Δ[1] ⟶ E}
    {y : E _⦋0⦌} (hc₁ : ι₁ ≫ c = j ≫ T) (hc₀ : ι₀ ≫ c = SSet.const y) (hc : IsFinalCone c y) :
    ∃ t : Δ[1] ⟶ E, ∀ {W : Over E} {o : W.left _⦋0⦌}, leftFibrations W.hom →
      IsStronglyInitial o →
        (IsLocalAlong (Over.homMk j rfl : Over.mk (j ≫ T) ⟶ Over.mk T) W ↔
          IsLocalAlong (Over.homMk (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1)) rfl :
            Over.mk (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1) ≫ t) ⟶ Over.mk t) W) := by
  let v : Δ[0] ⟶ cylinderCone L := pushout.inl _ _
  have hv : leftAnodyne v := by
    have h := cylinderCone.leftAnodyne_const_apex L
    rwa [cylinderCone.const_apex] at h
  let s : cylinderCone L ⟶ E := pushout.desc (SSet.const y) c ((comp_const _ _).trans hc₀.symm)
  have hsc : pushout.inr _ _ ≫ s = c := pushout.inr_desc _ _ _
  have hsy : s.app _ (cylinderCone.apex L) = y :=
    (SSet.yonedaEquiv_comp v s).symm.trans
      ((congrArg SSet.yonedaEquiv (pushout.inl_desc _ _ _)).trans (yonedaEquiv_const y))
  have hs : cylinderCone.base L ≫ s = j ≫ T := by
    rw [Category.assoc, hsc, hc₁]
  have hrT : cylinderCone.base L ≫ r ≫ T = j ≫ T :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) hr)
  have hcs : IsFinalCone (pushout.inr _ _ ≫ s) (s.app _ (cylinderCone.apex L)) := by
    rwa [hsc, hsy]
  obtain ⟨Φ, h₀, h₁, hΦ⟩ := exists_homotopy_of_isFinalOver_pre (cylinderCone.base L)
    (s₀ := r ≫ T) (s₁ := s) (hrT.trans hs.symm) (isFinalOver_pre_base s hcs)
  refine ⟨intervalToCylinder ≫ v ▷ Δ[1] ≫ Φ, fun {W o} hW ho => ?_⟩
  have h : ∀ {d : L ⟶ E} (hd : cylinderCone.base L ≫ s = d),
      IsLocalAlong (Over.homMk (cylinderCone.base L) hd : Over.mk d ⟶ Over.mk s) W := by
    rintro _ rfl
    exact isLocalAlong_base_of_isFinalCone s hcs hW ho
  let ρ : Over.mk (r ≫ T) ⟶ Over.mk T := Over.homMk r rfl
  have hρ : IsLocalAlong ρ W := isLocalAlong_of_leftAnodyne_comp hv r hr' T hW
  let i₀ : Over.mk (j ≫ T) ⟶ Over.mk (r ≫ T) := Over.homMk (cylinderCone.base L) hrT
  let i₁ : Over.mk (j ≫ T) ⟶ Over.mk T := Over.homMk j rfl
  have e : i₁ = i₀ ≫ ρ := Over.OverMorphism.ext hr.symm
  have h₁' : IsLocalAlong i₁ W ↔ IsLocalAlong i₀ W := by
    rw [e]
    exact ⟨fun h => IsLocalAlong.of_comp_right hρ h, fun h => IsLocalAlong.comp h hρ⟩
  exact h₁'.trans ((isLocalAlong_iff_of_homotopy hW (cylinderCone.base L) hv Φ h₀ h₁
    (hΦ.trans (congrArg (fst _ _ ≫ ·) hs)) hrT hs (h hs)).trans (isLocalAlong_ι₁_iff hW _))

end ComplementaryLemmas.DeformationTheory

end
