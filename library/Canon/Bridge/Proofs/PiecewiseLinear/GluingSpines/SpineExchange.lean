/-
A move of spines from a bipyramid in a space with two realisations.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.BipyramidShrink

/-!
# Exchanging the dual spine of a bipyramid in a space

A space holds a bipyramid, whose boundary may be glued to itself, and a part `O` off its interior.
If `O` with either dual spine of the bipyramid is realised piecewise linearly by an injective map,
the two polyhedra differ by an exchange: the shrunk spine is cut out, and the shells on both sides
are matched by the map of shells, the identity elsewhere.

## Main results

* `Canon.GluingSpines.isSpineExchange_of_realisations`: the exchange.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex BipyramidSpines Function

namespace Canon.GluingSpines

variable {Y G E F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
/-- The map of a space which on the shell of the bipyramid is the map of shells and elsewhere the
identity. -/
def shellChange (S T : Side) (φ : (Fin 3 → ℝ) → Y) (y : Y) : Y :=
  if y ∈ φ '' (S.shell \ frontier model.solid) then
    φ (S.transfer T (invFunOn φ (S.shell \ frontier model.solid) y)) else y

variable {S T : Side} {φ : (Fin 3 → ℝ) → Y} {O : Set Y}
  (hφ : ∀ u ∈ model.solid \ frontier model.solid, ∀ v ∈ model.solid, φ u = φ v → u = v)

/-- A shell off the boundary lies in the interior of the bipyramid. -/
theorem shell_sdiff_subset (S : Side) :
    S.shell \ frontier model.solid ⊆ model.solid \ frontier model.solid :=
  sdiff_subset_sdiff_left fun v hv ↦ ((S.mem_spine v).1 (S.shell_subset hv)).1

include hφ in
/-- On the shell the change is the map of shells. -/
theorem shellChange_apply (h : T.B = S.Bᶜ) {s : Fin 3 → ℝ} (hs : s ∈ S.shell) :
    shellChange S T φ (φ s) = φ (S.transfer T s) := by
  have hsolid := ((S.mem_spine s).1 (S.shell_subset hs)).1
  rw [shellChange]
  split_ifs with hmem
  · obtain ⟨u, hu, hus⟩ := hmem
    obtain rfl := hφ u (shell_sdiff_subset S hu) s hsolid hus
    rw [InjOn.leftInvOn_invFunOn (fun a ha b hb hab ↦
      hφ a (shell_sdiff_subset S ha) b (shell_sdiff_subset S hb).1 hab) hu]
  · have hf : s ∈ frontier model.solid := by_contra fun hf ↦ hmem ⟨s, ⟨hs, hf⟩, rfl⟩
    rw [(Side.transfer_of_mem_frontier h (S.shell_subset hs) hf).1]

/-- Off the bipyramid the change is the identity. -/
theorem shellChange_of_disjoint (hO : Disjoint O (φ '' (model.solid \ frontier model.solid)))
    {y : Y} (hy : y ∈ O) : shellChange S T φ y = y :=
  if_neg fun h ↦ hO.le_bot ⟨hy, image_mono (shell_sdiff_subset S) h⟩

/-- A point of a shell which goes to the boundary stays. -/
theorem transfer_eq_self (h : T.B = S.Bᶜ) {s : Fin 3 → ℝ} (hs : s ∈ S.shell)
    (hf : S.transfer T s ∈ frontier model.solid) : S.transfer T s = s := by
  have hT : S.transfer T s ∈ T.spine ∩ frontier model.solid :=
    ⟨T.shell_subset ((Side.bijOn_transfer h).mapsTo hs), hf⟩
  rw [Side.spine_inter_frontier h, ← S.shell_inter_frontier] at hT
  exact (Side.bijOn_transfer h).injOn hT.1 hs
    (Side.transfer_of_mem_frontier h (S.shell_subset hT.1) hf).1

include hφ in
/-- The change is injective. -/
theorem injOn_shellChange (h : T.B = S.Bᶜ)
    (hO : Disjoint O (φ '' (model.solid \ frontier model.solid))) :
    InjOn (shellChange S T φ) (O ∪ φ '' S.shell) := by
  have hT : ∀ s ∈ S.shell, S.transfer T s ∈ model.solid := fun s hs ↦
    ((T.mem_spine _).1 (T.shell_subset ((Side.bijOn_transfer h).mapsTo hs))).1
  have cross : ∀ y ∈ O, ∀ s ∈ S.shell, y = φ (S.transfer T s) → y = φ s := fun y hy s hs he ↦ by
    rw [he, transfer_eq_self h hs
      (by_contra fun hf ↦ hO.le_bot ⟨hy, _, ⟨hT s hs, hf⟩, he.symm⟩)]
  rintro y₁ (h₁ | ⟨s₁, hs₁, rfl⟩) y₂ (h₂ | ⟨s₂, hs₂, rfl⟩) he <;>
    simp only [shellChange_of_disjoint hO, shellChange_apply hφ h, *] at he
  · exact he
  · exact cross y₁ h₁ s₂ hs₂ he
  · exact (cross y₂ h₂ s₁ hs₁ he.symm).symm
  · by_cases hf : S.transfer T s₁ ∈ frontier model.solid
    · by_cases hf₂ : S.transfer T s₂ ∈ frontier model.solid
      · rwa [transfer_eq_self h hs₁ hf, transfer_eq_self h hs₂ hf₂] at he
      · rw [(Side.bijOn_transfer h).injOn hs₂ hs₁
          (hφ _ ⟨hT _ hs₂, hf₂⟩ _ (hT _ hs₁) he.symm)]
    · rw [(Side.bijOn_transfer h).injOn hs₁ hs₂ (hφ _ ⟨hT _ hs₁, hf⟩ _ (hT _ hs₂) he)]

include hφ in
/-- The change carries one shell onto the other. -/
theorem image_shellChange (h : T.B = S.Bᶜ)
    (hO : Disjoint O (φ '' (model.solid \ frontier model.solid))) :
    shellChange S T φ '' (O ∪ φ '' S.shell) = O ∪ φ '' T.shell := by
  rw [image_union, image_congr (fun y hy ↦ shellChange_of_disjoint hO hy), image_id', image_image,
    image_congr (fun s hs ↦ shellChange_apply hφ h hs), ← (Side.bijOn_transfer h).image_eq,
    image_image]

include hφ in
/-- The part off the shrunk spine. -/
theorem sdiff_image_pull (hO : Disjoint O (φ '' (model.solid \ frontier model.solid))) (S : Side) :
    (O ∪ φ '' S.spine) \ φ '' (S.pull '' (S.spine \ frontier model.solid)) =
      O ∪ φ '' S.shell := by
  have hI : ∀ v ∈ S.spine, S.pull v ∈ model.solid \ frontier model.solid := fun v hv ↦
    ⟨((S.mem_spine _).1 (S.pull_mem hv).1).1, (S.pull_mem hv).2⟩
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨hy | ⟨v, hv, rfl⟩, hn⟩
    · exact Or.inl hy
    rw [S.spine_eq] at hv
    rcases hv with ⟨w, hw, rfl⟩ | hv
    · by_cases hwf : w ∈ frontier model.solid
      · refine Or.inr (mem_image_of_mem _ ?_)
        exact (S.pull_inter_shell.symm.subset ⟨w, ⟨hw, hwf⟩, rfl⟩).2
      · exact absurd (mem_image_of_mem φ (mem_image_of_mem S.pull (show w ∈ S.spine \ _ from
          ⟨hw, hwf⟩))) hn
    · exact Or.inr (mem_image_of_mem _ hv)
  · rintro _ (hy | ⟨s, hs, rfl⟩)
    · refine ⟨Or.inl hy, ?_⟩
      rintro ⟨_, ⟨w, hw, rfl⟩, he⟩
      exact hO.le_bot ⟨hy, _, hI w hw.1, he⟩
    · refine ⟨Or.inr (mem_image_of_mem _ (S.shell_subset hs)), ?_⟩
      rintro ⟨_, ⟨w, hw, rfl⟩, he⟩
      have hsw := hφ _ (hI w hw.1) s ((S.mem_spine s).1 (S.shell_subset hs)).1 he
      obtain ⟨w', hw', he'⟩ := S.pull_inter_shell.subset ⟨mem_image_of_mem _ hw.1, hsw ▸ hs⟩
      exact hw.2 (S.injOn_pull hw'.1 hw.1 he' ▸ hw'.2)

include hφ in
/-- The shrunk spine meets what is off it in the shrunk rim. -/
theorem pull_inter_rest (hO : Disjoint O (φ '' (model.solid \ frontier model.solid))) (S : Side) :
    φ '' (S.pull '' S.spine) ∩ (O ∪ φ '' S.shell) =
      φ '' (S.pull '' (S.spine ∩ frontier model.solid)) := by
  have hI : ∀ u ∈ S.pull '' S.spine, u ∈ model.solid \ frontier model.solid := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨((S.mem_spine _).1 (S.pull_mem hv).1).1, (S.pull_mem hv).2⟩
  refine subset_antisymm ?_ fun y hy ↦ ⟨image_mono (image_mono inter_subset_left) hy,
    Or.inr (image_mono (fun u hu ↦ (S.pull_inter_shell.symm.subset hu).2) hy)⟩
  rintro _ ⟨⟨u, hu, rfl⟩, hy | ⟨s, hs, he⟩⟩
  · exact (hO.le_bot ⟨hy, u, hI u hu, rfl⟩).elim
  · obtain rfl := hφ u (hI u hu) s ((S.mem_spine s).1 (S.shell_subset hs)).1 he.symm
    exact mem_image_of_mem _ (S.pull_inter_shell.subset ⟨hu, hs⟩)

include hφ in
/-- A realisation is injective on the shrunk spine. -/
theorem injOn_comp_pull {V : Type*} (U : Side) {Q : Y → V}
    (hQ : InjOn Q (O ∪ φ '' U.spine)) : InjOn (Q ∘ φ ∘ U.pull) U.spine := fun _ hv _ hw he ↦
  U.injOn_pull hv hw (hφ _ ⟨((U.mem_spine _).1 (U.pull_mem hv).1).1, (U.pull_mem hv).2⟩ _
    ((U.mem_spine _).1 (U.pull_mem hw).1).1 (hQ (Or.inr (mem_image_of_mem _ (U.pull_mem hv).1))
      (Or.inr (mem_image_of_mem _ (U.pull_mem hw).1)) he))

include hφ in
/-- Two realisations of a space with a bipyramid in it, one of the part `O` with the first dual
spine and one of `O` with the second, differ by an exchange. -/
theorem isSpineExchange_of_realisations (h : T.B = S.Bᶜ)
    (hO : Disjoint O (φ '' (model.solid \ frontier model.solid)))
    {ι : Type*} [Finite ι] {C : ι → Set G} {ψ : ι → G → Y} (hC : ∀ i, IsCompactPolyhedron (C i))
    (hOC : O = ⋃ i, ψ i '' C i) {P : SimplicialComplex ℝ E} {P' : SimplicialComplex ℝ F}
    {R : Y → E} {R' : Y → F} (hP : P.space = R '' (O ∪ φ '' S.spine))
    (hP' : P'.space = R' '' (O ∪ φ '' T.spine)) (hR : InjOn R (O ∪ φ '' S.spine))
    (hR' : InjOn R' (O ∪ φ '' T.spine))
    (hψ : ∀ i, IsPiecewiseAffineOn (R ∘ ψ i) (C i))
    (hψ' : ∀ i, IsPiecewiseAffineOn (R' ∘ ψ i) (C i))
    (hS : IsPiecewiseAffineOn (R ∘ φ) S.spine) (hT : IsPiecewiseAffineOn (R' ∘ φ) T.spine) :
    IsSpineExchange model.solid S.spine T.spine P P' := by
  have : Nonempty Y := ⟨φ 0⟩
  have hpull : ∀ U : Side, MapsTo U.pull U.spine U.spine := fun U v hv ↦ (U.pull_mem hv).1
  have hsub : ∀ U : Side, O ∪ φ '' U.shell ⊆ O ∪ φ '' U.spine := fun U ↦
    union_subset_union_right _ (image_mono U.shell_subset)
  have hrest : P.space \ (R ∘ φ ∘ S.pull) '' (S.spine \ frontier model.solid) =
      R '' (O ∪ φ '' S.shell) := by
    rw [hP, image_comp, image_comp, ← hR.image_sdiff_subset (image_subset_iff.2 fun u hu ↦
      Or.inr (mem_image_of_mem _ ?_)), sdiff_image_pull hφ hO]
    obtain ⟨v, hv, rfl⟩ := hu
    exact hpull S hv.1
  have hpieces : R '' (O ∪ φ '' S.shell) = (⋃ i, (R ∘ ψ i) '' C i) ∪ (R ∘ φ) '' S.shell := by
    simp only [image_union, hOC, image_iUnion, image_comp]
  have hcompact : IsCompactPolyhedron (R '' (O ∪ φ '' S.shell)) := hpieces ▸
    isCompactPolyhedron_union (isCompactPolyhedron_iUnion fun i ↦
      isCompactPolyhedron_image (hC i) (hψ i))
      (isCompactPolyhedron_image S.isCompactPolyhedron_shell (hS.mono S.shell_subset))
  let k : E → F := fun x ↦ R' (shellChange S T φ (invFunOn R (O ∪ φ '' S.spine) x))
  have hk : ∀ y ∈ O ∪ φ '' S.shell, k (R y) = R' (shellChange S T φ y) := fun y hy ↦ by
    simp only [k, hR.leftInvOn_invFunOn (hsub S hy)]
  have hkO : ∀ i, IsPiecewiseAffineOn k ((R ∘ ψ i) '' C i) := fun i ↦
    isPiecewiseAffineOn_of_comp_polyhedron (hC i) (hψ i) (hψ' i) fun x hx ↦ by
      have hxO : ψ i x ∈ O := hOC ▸ mem_iUnion.2 ⟨i, x, hx, rfl⟩
      simp only [comp_apply, hk _ (Or.inl hxO), shellChange_of_disjoint hO hxO]
  have hks : IsPiecewiseAffineOn k ((R ∘ φ) '' S.shell) :=
    isPiecewiseAffineOn_of_comp_polyhedron S.isCompactPolyhedron_shell (hS.mono S.shell_subset)
      (hT.comp (Side.isPiecewiseAffineOn_transfer h)
        fun s hs ↦ T.shell_subset ((Side.bijOn_transfer h).mapsTo hs))
      fun s hs ↦ by
        simp only [comp_apply, hk _ (Or.inr (mem_image_of_mem _ hs)), shellChange_apply hφ h hs]
  have hkPA : IsPiecewiseAffineOn k (R '' (O ∪ φ '' S.shell)) := by
    have hcl : ∀ i, IsClosed ((R ∘ ψ i) '' C i) := fun i ↦
      (isCompact_of_isCompactPolyhedron (isCompactPolyhedron_image (hC i) (hψ i))).isClosed
    rw [hpieces]
    refine IsPiecewiseAffineOn.union (isClosed_iUnion_of_finite hcl)
      (isCompact_of_isCompactPolyhedron (isCompactPolyhedron_image S.isCompactPolyhedron_shell
        (hS.mono S.shell_subset))).isClosed
      (isPiecewiseAffineOn_of_finite_cover hcl subset_rfl
        fun i ↦ (hkO i).mono inter_subset_right) hks
  have hkimage : k '' (R '' (O ∪ φ '' S.shell)) = R' '' (O ∪ φ '' T.shell) := by
    rw [image_image, image_congr hk, ← image_image R', image_shellChange hφ h hO]
  refine ⟨R ∘ φ ∘ S.pull, R' ∘ φ ∘ T.pull, k,
    isPLEmbeddingOn_of_injOn S.isCompactPolyhedron
      (hS.comp (S.isPiecewiseAffineOn_pull _) (hpull S)) (injOn_comp_pull hφ S hR),
    ?_, ?_, isPLEmbeddingOn_of_injOn T.isCompactPolyhedron
      (hT.comp (T.isPiecewiseAffineOn_pull _) (hpull T)) (injOn_comp_pull hφ T hR'), ?_, ?_, ?_, ?_⟩
  · rw [hP]
    rintro _ ⟨v, hv, rfl⟩
    exact mem_image_of_mem _ (Or.inr (mem_image_of_mem _ (hpull S hv)))
  · convert ((isCompact_of_isCompactPolyhedron hcompact).isClosed.isOpen_compl.preimage
      (continuous_subtype_val (p := (· ∈ P.space)))) using 1
    ext ⟨x, hx⟩
    rw [mem_preimage, mem_preimage, ← hrest, mem_compl_iff, mem_sdiff, and_iff_right hx, not_not]
  · rw [hrest]
    refine isPLEmbeddingOn_of_injOn hcompact hkPA ?_
    rintro _ ⟨y₁, h₁, rfl⟩ _ ⟨y₂, h₂, rfl⟩ he
    rw [hk _ h₁, hk _ h₂] at he
    have himg := image_shellChange hφ h hO
    rw [injOn_shellChange hφ h hO h₁ h₂ (hR' (hsub T (himg ▸ mem_image_of_mem _ h₁))
      (hsub T (himg ▸ mem_image_of_mem _ h₂)) he)]
  · rw [hrest, hkimage, hP', image_comp, image_comp, ← image_union]
    refine congrArg (R' '' ·) ?_
    conv_rhs => rw [T.spine_eq, image_union, ← union_assoc, union_comm O, union_assoc]
  · rw [hrest, hkimage, image_comp, image_comp, ← hR'.image_inter
      (image_subset_iff.2 fun u hu ↦ Or.inr (mem_image_of_mem _ ?_)) (hsub T),
      pull_inter_rest hφ hO, ← image_comp, ← image_comp]
    · rfl
    · obtain ⟨v, hv, rfl⟩ := hu
      exact hpull T hv
  · rintro x ⟨hx, hxf⟩
    have hxS : x ∈ S.spine ∩ frontier model.solid := Side.spine_inter_frontier h ▸ ⟨hx, hxf⟩
    have hxs : S.pull x ∈ S.shell :=
      (S.pull_inter_shell.symm.subset (mem_image_of_mem _ hxS)).2
    simp only [comp_apply, hk _ (Or.inr (mem_image_of_mem _ hxs)), shellChange_apply hφ h hxs,
      (Side.transfer_of_mem_frontier h hxS.1 hxf).2]

end Canon.GluingSpines
