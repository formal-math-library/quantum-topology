import Canon.Lemmas.DecompositionSpace.BallToBall.Relation

/-!
# The block put in around a singular value

Let `f` be a surjection of a compact metric space fixing a closed rim, and let `ψ` shrink the
space into a small set around a singular value, fixing a smaller set, the core, pointwise.
Over the range of `ψ` we replace `f` by a relation that is `ψ` over the core and is a shrunken
copy of `f` followed backwards and forwards elsewhere. It makes the fibre over the singular
value a single point, agrees with `f` over the shrunken rim, and its singular points are again
modelled on `f`.
-/

open Set Metric Topology

namespace DecompositionSpace.BallToBall

variable {X : Type*} [MetricSpace X]

/-- The data put in around the singular value `s`, inside `U`: a shrinking `toFun` of the space
that fixes the closed neighbourhood `core` of `s` and is in general position with respect to the
singular values of `f`. -/
structure Insertion (f : X → X) (rim : Set X) (s : X) (U : Set X) where
  /-- The shrinking map. -/
  toFun : X → X
  /-- The set fixed by the shrinking map. -/
  core : Set X
  continuous_toFun : Continuous toFun
  injective : Function.Injective toFun
  range_subset : range toFun ⊆ U
  disjoint_rim : ∀ z ∈ rim, z ∉ range toFun
  isClosed_core : IsClosed core
  mem_interior : s ∈ interior core
  fixed : ∀ z ∈ core, toFun z = z
  core_regular : ∀ z ∈ core, z ∈ singularValues f → z ∈ interior core
  isOpen_image : IsOpen (toFun '' rimᶜ)
  rim_avoid : ∀ z ∈ rim, toFun z ∉ singularValues f
  avoid : ∀ z ∈ singularValues f, z ∉ core → toFun z ∉ closure (singularValues f)
  avoid_preimage :
    ∀ z, z ∉ core → toFun z ∈ singularValues f → z ∉ closure (singularValues f)

/-- The standing hypotheses on the map and its rim: it is a continuous surjection, the identity
on the closed rim, and the rim is its own preimage. -/
structure Setting (f : X → X) (rim : Set X) : Prop where
  continuous : Continuous f
  surjective : Function.Surjective f
  isClosed_rim : IsClosed rim
  map_rim : ∀ x ∈ rim, f x = x
  preimage_rim : ∀ x, f x ∈ rim → x ∈ rim

variable {f : X → X} {rim : Set X} {s : X} {U : Set X}

/-- A point over the rim is fixed. -/
theorem Setting.eq_of_map_mem (hS : Setting f rim) {x : X} (hx : f x ∈ rim) : f x = x :=
  hS.map_rim x (hS.preimage_rim x hx)

/-- The rim contains no singular value. -/
theorem Setting.not_singular_rim (hS : Setting f rim) {z : X} (hz : z ∈ rim) :
    z ∉ singularValues f := by
  rintro ⟨x, x', hx, hx', hne⟩
  exact hne ((hS.eq_of_map_mem (hx ▸ hz)).symm.trans
    (hx.trans (hx'.symm.trans (hS.eq_of_map_mem (hx' ▸ hz)))))

namespace Insertion

variable (I : Insertion f rim s U)

/-- The core lies in the range of the shrinking map. -/
theorem core_subset_range : I.core ⊆ range I.toFun := fun z hz => ⟨z, I.fixed z hz⟩

/-- The core misses the rim. -/
theorem not_mem_rim_of_core {z : X} (hz : z ∈ I.core) : z ∉ rim := fun h =>
  I.disjoint_rim z h (I.core_subset_range hz)

/-- Only core points are carried into the core. -/
theorem mem_core_of_map {z : X} (h : I.toFun z ∈ I.core) : z ∈ I.core := by
  have := I.injective (I.fixed _ h)
  rwa [this] at h

/-- The replacement for `f` over the range of the shrinking map. -/
def piece : Set (X × X) :=
  {p | f p.1 ∈ I.core ∧ p.2 = I.toFun p.1} ∪
    {p | ∃ u, p.2 = I.toFun u ∧ f p.1 = I.toFun (f u) ∧ f u ∉ interior I.core}

/-- The piece lies over the range of the shrinking map. -/
theorem piece_subset {p : X × X} (hp : p ∈ I.piece) :
    f p.1 ∈ range I.toFun ∧ p.2 ∈ range I.toFun := by
  rcases hp with ⟨h, h'⟩ | ⟨u, h, h', -⟩
  · exact ⟨I.core_subset_range h, p.1, h'.symm⟩
  · exact ⟨⟨f u, h'.symm⟩, u, h.symm⟩

/-- The piece is compact. -/
theorem isCompact_piece [CompactSpace X] (hS : Setting f rim) : IsCompact I.piece := by
  refine IsCompact.union ?_ ?_
  · exact ((I.isClosed_core.preimage (hS.continuous.comp continuous_fst)).inter
      (isClosed_eq continuous_snd (I.continuous_toFun.comp continuous_fst))).isCompact
  · have hK : IsCompact {q : X × X | f q.1 = I.toFun (f q.2) ∧ f q.2 ∈ (interior I.core)ᶜ} :=
      ((isClosed_eq (hS.continuous.comp continuous_fst)
        (I.continuous_toFun.comp (hS.continuous.comp continuous_snd))).inter
        (isOpen_interior.isClosed_compl.preimage (hS.continuous.comp continuous_snd))).isCompact
    convert hK.image (continuous_fst.prodMk (I.continuous_toFun.comp continuous_snd)) using 1
    ext ⟨a, b⟩
    constructor
    · rintro ⟨u, rfl, h', h''⟩
      exact ⟨(a, u), ⟨h', h''⟩, rfl⟩
    · rintro ⟨⟨a', u⟩, ⟨h', h''⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨u, rfl, h', h''⟩

/-- Every point over the range is related to a point of the range. -/
theorem exists_piece_right (hS : Setting f rim) {a : X} (ha : f a ∈ range I.toFun) :
    ∃ b, (a, b) ∈ I.piece := by
  by_cases hc : f a ∈ I.core
  · exact ⟨I.toFun a, Or.inl ⟨hc, rfl⟩⟩
  obtain ⟨w, hw⟩ := ha
  obtain ⟨u, rfl⟩ := hS.surjective w
  refine ⟨I.toFun u, Or.inr ⟨u, rfl, hw.symm, fun h => hc ?_⟩⟩
  rw [← hw, I.fixed _ (interior_subset h)]
  exact interior_subset h

/-- Every point of the range is related to a point over it. -/
theorem exists_piece_left (hS : Setting f rim) {b : X} (hb : b ∈ range I.toFun) :
    ∃ a, (a, b) ∈ I.piece := by
  obtain ⟨u, rfl⟩ := hb
  by_cases hc : f u ∈ I.core
  · exact ⟨u, Or.inl ⟨hc, rfl⟩⟩
  obtain ⟨a, ha⟩ := hS.surjective (I.toFun (f u))
  exact ⟨a, Or.inr ⟨u, rfl, ha, fun h => hc (interior_subset h)⟩⟩

/-- Over the core the piece is the graph of the shrinking map. -/
theorem eq_of_map_core {a b : X} (hp : (a, b) ∈ I.piece) (ha : f a ∈ I.core) :
    b = I.toFun a := by
  rcases hp with ⟨-, h⟩ | ⟨u, h, h', h''⟩
  · exact h
  dsimp only at h h'
  have hw : f u ∈ I.core := I.mem_core_of_map (h' ▸ ha)
  rw [I.fixed _ hw] at h'
  rw [h, eq_of_not_mem_singularValues (fun hs => h'' (I.core_regular _ hw hs)) h']

/-- A point `toFun u` with `u` over the core is related to `u` only. -/
theorem eq_of_toFun_core {a u : X} (hp : (a, I.toFun u) ∈ I.piece) (hu : f u ∈ I.core) :
    a = u := by
  rcases hp with ⟨-, h⟩ | ⟨v, h, h', h''⟩
  · exact (I.injective h).symm
  obtain rfl := I.injective h
  dsimp only at h'
  rw [I.fixed _ hu] at h'
  exact eq_of_not_mem_singularValues (fun hs => h'' (I.core_regular _ hu hs)) h'

/-- Over the shrunken rim the piece agrees with `f`. -/
theorem map_eq_of_rim (hS : Setting f rim) {a b : X} (hp : (a, b) ∈ I.piece)
    (ha : f a ∈ I.toFun '' rim) : b = f a := by
  obtain ⟨σ, hσ, hσa⟩ := ha
  rcases hp with ⟨h, -⟩ | ⟨u, h, h', -⟩
  · exact absurd hσ (I.not_mem_rim_of_core (I.mem_core_of_map (hσa ▸ h)))
  dsimp only at h h'
  have hu : f u = σ := I.injective (h'.symm.trans hσa.symm)
  rw [h, h', hS.eq_of_map_mem (x := u) (hu ▸ hσ)]

/-- The shrunken rim is related only to what `f` carries onto it. -/
theorem map_eq_of_toFun_rim (hS : Setting f rim) {a b : X} (hp : (a, b) ∈ I.piece)
    (hb : b ∈ I.toFun '' rim) : f a = b := by
  obtain ⟨σ, hσ, rfl⟩ := hb
  rcases hp with ⟨h, h'⟩ | ⟨u, h, h', -⟩
  · obtain rfl := I.injective h'
    dsimp only at h
    rw [hS.map_rim _ hσ] at h
    exact absurd hσ (I.not_mem_rim_of_core h)
  obtain rfl := I.injective h
  dsimp only at h'
  rwa [hS.map_rim _ hσ] at h'

/-- A singular point of the second factor is `toFun u` for `u` over a point outside the core
that the shrinking map carries to a singular value. -/
theorem singular_piece (hS : Setting f rim) {b : X} (hb : b ∈ singular I.piece) :
    ∃ u, b = I.toFun u ∧ f u ∉ I.core ∧ u ∉ rim ∧ I.toFun (f u) ∈ singularValues f ∧
      fibre I.piece b ⊆ f ⁻¹' {I.toFun (f u)} := by
  obtain ⟨a, a', ha, ha', hne⟩ := hb
  obtain ⟨u, rfl⟩ := (I.piece_subset ha).2
  have hu : f u ∉ I.core := fun h =>
    hne ((I.eq_of_toFun_core ha h).trans (I.eq_of_toFun_core ha' h).symm)
  have key : ∀ c, (c, I.toFun u) ∈ I.piece → f c = I.toFun (f u) := by
    rintro c (⟨h, h'⟩ | ⟨v, h, h', -⟩)
    · exact absurd (I.injective h' ▸ h) hu
    · rw [I.injective h]
      exact h'
  have hsing : I.toFun (f u) ∈ singularValues f := ⟨a, a', key a ha, key a' ha', hne⟩
  refine ⟨u, rfl, hu, fun h => ?_, hsing, fun c hc => key c hc⟩
  exact I.rim_avoid (f u) ((hS.map_rim u h).symm ▸ h) hsing

/-- A singular point of the first factor lies over the image of a singular value outside the
core. -/
theorem singular_transpose_piece {a : X} (ha : a ∈ singular (transpose I.piece)) :
    ∃ w, f a = I.toFun w ∧ w ∉ I.core ∧ w ∈ singularValues f ∧
      fibre (transpose I.piece) a ⊆ I.toFun '' (f ⁻¹' {w}) := by
  obtain ⟨b, b', hb, hb', hne⟩ := ha
  have hc : f a ∉ I.core := fun h =>
    hne ((I.eq_of_map_core hb h).trans (I.eq_of_map_core hb' h).symm)
  obtain ⟨w, hw⟩ := (I.piece_subset (p := (a, b)) hb).1
  have key : ∀ c, (a, c) ∈ I.piece → ∃ u, c = I.toFun u ∧ f u = w := by
    rintro c (⟨h, -⟩ | ⟨u, h, h', -⟩)
    · exact absurd h hc
    · exact ⟨u, h, I.injective (h'.symm.trans hw.symm)⟩
  obtain ⟨u, rfl, hu⟩ := key b hb
  obtain ⟨u', rfl, hu'⟩ := key b' hb'
  refine ⟨w, hw.symm, fun h => hc ?_, ⟨u, u', hu, hu', fun he => hne (he ▸ rfl)⟩, ?_⟩
  · rwa [← hw, I.fixed w h]
  · intro c hc'
    obtain ⟨v, rfl, hv⟩ := key c hc'
    exact ⟨v, hv, rfl⟩

variable [CompactSpace X] [Nonempty X]

/-- The shrinking map off the rim, as an open partial homeomorphism. -/
noncomputable def partialHomeo : OpenPartialHomeomorph X X :=
  injectivePart I.toFun I.continuous_toFun (I.toFun '' rimᶜ) I.isOpen_image
    (image_subset_range _ _) fun _ _ _ h => I.injective h

/-- The source of the shrinking map as a partial homeomorphism is the complement of the rim. -/
theorem partialHomeo_source : I.partialHomeo.source = rimᶜ :=
  I.injective.preimage_image rimᶜ

/-- `f` over the values that are not limits of singular values, as an open partial
homeomorphism. -/
noncomputable def regularPart (hS : Setting f rim) : OpenPartialHomeomorph X X :=
  injectivePart f hS.continuous (closure (singularValues f))ᶜ isClosed_closure.isOpen_compl
    (fun y _ => hS.surjective y)
    fun _ _ hb h => eq_of_not_mem_singularValues (fun hs => hb (subset_closure hs)) h

/-- Around a singular point of the second factor the piece is modelled on `f`, the model having
its targets over the open part of the range. -/
theorem exists_model_piece (hS : Setting f rim) {b : X} (hb : b ∈ singular I.piece) :
    ∃ (η e : OpenPartialHomeomorph X X) (t : X), IsModel f I.piece η e ∧
      t ∈ singularValues f ∧ t ∈ e.source ∧ e t = b ∧
      η.target ⊆ f ⁻¹' (I.toFun '' rimᶜ) ∧ e.target ⊆ I.toFun '' rimᶜ := by
  obtain ⟨u₀, rfl, hu₀, hr₀, hs₀, -⟩ := I.singular_piece hS hb
  set P := I.partialHomeo with hP
  set F := regularPart hS with hF
  set e := ((P.symm.trans F.symm).trans P).restrOpen I.coreᶜ I.isClosed_core.isOpen_compl
    with he
  set η := OpenPartialHomeomorph.ofSet (f ⁻¹' e.source) (e.open_source.preimage hS.continuous)
    with hη
  have hPs : P.source = rimᶜ := I.partialHomeo_source
  have hsrc : ∀ z ∈ e.source, ∃ u, f u ∉ closure (singularValues f) ∧
      I.toFun (f u) = z ∧ z ∉ I.core ∧ e z = I.toFun u ∧ z ∈ I.toFun '' rimᶜ := by
    rintro z ⟨⟨⟨hz₁, hz₂⟩, -⟩, hz₄⟩
    have h1 : f (F.symm (P.symm z)) = P.symm z := F.right_inv hz₂
    refine ⟨F.symm (P.symm z), ?_, ?_, hz₄, rfl, hz₁⟩
    · rw [h1]
      exact hz₂
    · rw [h1]
      exact P.right_inv hz₁
  have hmem₀ : I.toFun (f u₀) ∈ e.source ∧ e (I.toFun (f u₀)) = I.toFun u₀ := by
    have hw₀ : f u₀ ∉ closure (singularValues f) := I.avoid_preimage _ hu₀ hs₀
    have hw₀' : f u₀ ∈ P.source := by
      rw [hPs]
      exact fun h => hr₀ (hS.preimage_rim _ h)
    have h1 : P.symm (I.toFun (f u₀)) = f u₀ := P.left_inv hw₀'
    have h2 : F.symm (f u₀) = u₀ := F.left_inv (x := u₀) hw₀
    refine ⟨⟨⟨⟨P.map_source hw₀', ?_⟩, ?_⟩, fun h => hu₀ (I.mem_core_of_map h)⟩, ?_⟩
    · show P.symm (I.toFun (f u₀)) ∈ (closure (singularValues f))ᶜ
      rw [h1]
      exact hw₀
    · show F.symm (P.symm (I.toFun (f u₀))) ∈ P.source
      rw [h1, h2, hPs]
      exact hr₀
    · show P (F.symm (P.symm (I.toFun (f u₀)))) = I.toFun u₀
      rw [h1, h2]
      rfl
  refine ⟨η, e, I.toFun (f u₀), ⟨rfl, ?_, ?_⟩, hs₀, hmem₀.1, hmem₀.2, ?_, ?_⟩
  · intro a ha
    obtain ⟨u, -, hu, hz, heq, -⟩ := hsrc _ ha
    refine Or.inr ⟨u, heq, hu.symm, fun h => hz ?_⟩
    rw [← hu, I.fixed _ (interior_subset h)]
    exact interior_subset h
  · rintro ⟨a, b⟩ hp hcase
    suffices h : f a ∈ e.source ∧ b = e (f a) from ⟨a, h.1, by rw [h.2]; rfl⟩
    rcases hcase with ha | hb
    · obtain ⟨u, hu', hu, hz, heq, -⟩ := hsrc _ (show f a ∈ e.source from ha)
      refine ⟨ha, ?_⟩
      rcases hp with ⟨h, -⟩ | ⟨v, h, h', -⟩
      · exact absurd h hz
      dsimp only at h h'
      rw [heq, h, eq_of_not_mem_singularValues (fun hs => hu' (subset_closure hs))
        (I.injective (h'.symm.trans hu.symm))]
    · have hbz := e.map_target hb
      have hb' : e (e.symm b) = b := e.right_inv hb
      obtain ⟨u, hu', hu, hz, heq, -⟩ := hsrc _ hbz
      rw [hb'] at heq
      have hfu : f u ∉ I.core := fun h => hz (by rw [← hu, I.fixed _ h]; exact h)
      rcases hp with ⟨h, h'⟩ | ⟨v, h, h', -⟩
      · dsimp only at h h'
        exact absurd (I.injective (h'.symm.trans heq) ▸ h) hfu
      dsimp only at h h'
      rw [I.injective (h.symm.trans heq), hu] at h'
      rw [h']
      exact ⟨hbz, hb'.symm⟩
  · intro a ha
    obtain ⟨u, -, -, -, -, hr⟩ := hsrc _ (show f a ∈ e.source from ha)
    exact hr
  · intro c hc
    exact hc.1.1

/-- Around a singular point of the first factor the piece with its factors exchanged is modelled
on `f`. -/
theorem exists_model_transpose_piece (hS : Setting f rim) {a : X}
    (ha : a ∈ singular (transpose I.piece)) :
    ∃ (η e : OpenPartialHomeomorph X X) (t : X), IsModel f (transpose I.piece) η e ∧
      t ∈ singularValues f ∧ t ∈ e.source ∧ e t = a ∧
      η.target ⊆ I.toFun '' rimᶜ ∧ e.target ⊆ f ⁻¹' (I.toFun '' rimᶜ) := by
  obtain ⟨w₀, hw₀, hc₀, hs₀, -⟩ := I.singular_transpose_piece ha
  set P := I.partialHomeo with hP
  set F := regularPart hS with hF
  set e := (P.trans F.symm).restrOpen I.coreᶜ I.isClosed_core.isOpen_compl with he
  set η := P.restrOpen (f ⁻¹' e.source) (e.open_source.preimage hS.continuous) with hη
  have hPs : P.source = rimᶜ := I.partialHomeo_source
  have hsrc : ∀ w ∈ e.source, w ∉ rim ∧ I.toFun w ∉ closure (singularValues f) ∧
      w ∉ I.core ∧ f (e w) = I.toFun w := by
    rintro w ⟨⟨hw₁, hw₂⟩, hw₃⟩
    exact ⟨hPs.subset hw₁, hw₂, hw₃, F.right_inv hw₂⟩
  have hmem₀ : w₀ ∈ e.source ∧ e w₀ = a := by
    have hK := I.avoid w₀ hs₀ hc₀
    refine ⟨⟨⟨?_, hK⟩, hc₀⟩, ?_⟩
    · exact hPs.symm.subset fun h => hS.not_singular_rim h hs₀
    · show F.symm (I.toFun w₀) = a
      rw [← hw₀]
      exact F.left_inv (x := a) (hw₀ ▸ hK : f a ∉ closure (singularValues f))
  have hηs : η.source = f ⁻¹' e.source := by
    ext u
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [hPs]
    intro hu
    exact (hsrc _ h).1 ((hS.map_rim u hu).symm ▸ hu)
  refine ⟨η, e, w₀, ⟨hηs, ?_, ?_⟩, hs₀, hmem₀.1, hmem₀.2, ?_, ?_⟩
  · intro u hu
    obtain ⟨-, -, hc, he'⟩ := hsrc _ (hηs.subset hu)
    exact Or.inr ⟨u, rfl, he', fun h => hc (interior_subset h)⟩
  · rintro ⟨b, c⟩ hp hcase
    suffices h : ∃ u, f u ∈ e.source ∧ b = I.toFun u ∧ c = e (f u) by
      obtain ⟨u, hu, rfl, rfl⟩ := h
      exact ⟨u, hηs.symm.subset hu, rfl⟩
    rcases hcase with hb | hc
    · have hu := hηs.subset (η.map_target hb)
      have hbu : I.toFun (η.symm b) = b := η.right_inv hb
      refine ⟨η.symm b, hu, hbu.symm, ?_⟩
      obtain ⟨-, hK, hcore, he'⟩ := hsrc _ hu
      rcases hp with ⟨h, h'⟩ | ⟨v, h, h', -⟩
      · change f c ∈ I.core at h
        change b = I.toFun c at h'
        exact absurd ((I.injective (hbu.trans h')).symm ▸ h) hcore
      change b = I.toFun v at h
      change f c = I.toFun (f v) at h'
      rw [← I.injective (hbu.trans h)] at h'
      exact eq_of_not_mem_singularValues (fun hs => hK (subset_closure (he' ▸ hs)))
        (h'.trans he'.symm)
    · have hw := e.map_target hc
      have hcw : e (e.symm c) = c := e.right_inv hc
      obtain ⟨-, -, hcore, he'⟩ := hsrc _ hw
      rw [hcw] at he'
      rcases hp with ⟨h, -⟩ | ⟨v, h, h', -⟩
      · change f c ∈ I.core at h
        rw [he'] at h
        exact absurd (I.mem_core_of_map h) hcore
      change b = I.toFun v at h
      change f c = I.toFun (f v) at h'
      have hv : f v = e.symm c := (I.injective (he'.symm.trans h')).symm
      exact ⟨v, hv ▸ hw, h, by rw [hv, hcw]⟩
  · intro b hb
    exact hb.1
  · intro c hc
    have hw := e.map_target hc
    have he' := (hsrc _ hw).2.2.2
    rw [e.right_inv hc] at he'
    exact ⟨e.symm c, (hsrc _ hw).1, he'.symm⟩

omit [Nonempty X] in
/-- The piece has finitely many large fibres. -/
theorem null_piece (hS : Setting f rim)
    (hnull : ∀ ε > (0 : ℝ), (bigValues {p : X × X | f p.1 = p.2} ε).Finite) {ε : ℝ}
    (hε : 0 < ε) : (bigValues I.piece ε).Finite := by
  refine ((hnull ε hε).biUnion (t := fun z => {b | ∃ u, b = I.toFun u ∧
    f u ∉ closure (singularValues f) ∧ I.toFun (f u) = z}) fun z _ => ?_).subset ?_
  · refine Set.Subsingleton.finite ?_
    rintro b ⟨u, rfl, hu, rfl⟩ b' ⟨u', rfl, -, hz⟩
    rw [eq_of_not_mem_singularValues (fun hs => hu (subset_closure hs)) (I.injective hz)]
  · rintro b ⟨hb, hd⟩
    obtain ⟨u, rfl, hu, -, hs, hsub⟩ := I.singular_piece hS hb
    exact mem_iUnion₂.2 ⟨I.toFun (f u), ⟨hs, hd.trans
      (diam_mono hsub isBounded_of_compactSpace)⟩, u, rfl, I.avoid_preimage _ hu hs, rfl⟩

omit [Nonempty X] in
/-- The piece with its factors exchanged has finitely many large fibres. -/
theorem null_transpose_piece
    (hnull : ∀ ε > (0 : ℝ), (bigValues {p : X × X | f p.1 = p.2} ε).Finite) {ε : ℝ}
    (hε : 0 < ε) : (bigValues (transpose I.piece) ε).Finite := by
  obtain ⟨δ, hδ, hδ'⟩ :=
    exists_diam_image_lt isCompact_univ I.continuous_toFun.continuousOn hε
  refine ((hnull δ hδ).biUnion (t := fun w => {a | f a = I.toFun w ∧
    I.toFun w ∉ closure (singularValues f)}) fun w _ => ?_).subset ?_
  · refine Set.Subsingleton.finite ?_
    rintro a ⟨ha, hK⟩ a' ⟨ha', -⟩
    exact eq_of_not_mem_singularValues (fun hs => hK (subset_closure (ha' ▸ hs)))
      (ha.trans ha'.symm)
  · rintro a ⟨ha, hd⟩
    obtain ⟨w, hw, hc, hs, hsub⟩ := I.singular_transpose_piece ha
    refine mem_iUnion₂.2 ⟨w, ⟨hs, not_lt.1 fun hlt => ?_⟩, hw, I.avoid w hs hc⟩
    exact absurd (hd.trans (diam_mono hsub isBounded_of_compactSpace))
      (not_le.2 (hδ' _ (subset_univ _) hlt))

end Insertion

end DecompositionSpace.BallToBall
