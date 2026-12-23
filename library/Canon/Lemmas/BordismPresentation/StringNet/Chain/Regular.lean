import Canon.Lemmas.BordismPresentation.StringNet.Chain.Choices

/-!
# Every layout is joined to a regular straight one

Vertices put on edges leave no loop and give every face three vertices. Cutting off ears then
separates the vertices of every face, and the faces are drawn again as straight convex polygons.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- The vertices of a face. -/
def faceVertices (M : CombinatorialMapB D V E F) (f : F) : Set V :=
  M.vert '' {d | M.face d = f}

/-- A set of darts kept by the face walk contains the face of each of its darts. -/
theorem mem_of_mapsTo_nextDart {K : Set D} (hK : MapsTo (nextDart M) K K) {a b : D} (ha : a ∈ K)
    (h : M.face b = M.face a) : b ∈ K :=
  CombinatorialMapB.mem_of_sameCycle_of_mapsTo hK ha ((M.face_eq_iff _ _).1 h.symm)

/-- A face of three vertices has three sides. -/
theorem nextDart_nextDart_ne {d : D} (h : 3 ≤ (faceVertices M (M.face d)).ncard) :
    nextDart M (nextDart M d) ≠ d := fun e => by
  have hK : MapsTo (nextDart M) {d, nextDart M d} {d, nextDart M d} := by
    rintro z (rfl | rfl)
    · exact .inr rfl
    · exact .inl e
  have hsub : faceVertices M (M.face d) ⊆ {M.vert d, M.vert (nextDart M d)} := by
    rintro _ ⟨b, hb, rfl⟩
    rcases mem_of_mapsTo_nextDart hK (.inl rfl) hb with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  have h1 := Set.ncard_le_ncard hsub
  have h2 : ({M.vert d, M.vert (nextDart M d)} : Set V).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  omega

/-- A face of three vertices with a repeated vertex has an ear at a repeated vertex. -/
theorem exists_ear {g : F}
    (h3 : 3 ≤ (faceVertices M g).ncard) {a a' : D} (ha : M.face a = g) (ha' : M.face a' = g)
    (hne : a ≠ a') (hvert : M.vert a = M.vert a') :
    ∃ x, M.face x = g ∧ M.vert x ≠ M.vert (nextDart M (nextDart M x)) ∧
      ∃ b, M.face b = g ∧ b ≠ nextDart M x ∧ M.vert b = M.vert (nextDart M x) := by
  by_contra hno
  push Not at hno
  let U : Set D := {z | M.face z = g ∧ ∀ b, M.face b = g → M.vert b = M.vert z → b = z}
  have alt : ∀ z, M.face z = g → nextDart M z ∉ U →
      M.vert z = M.vert (nextDart M (nextDart M z)) := fun z hz hzU => by
    by_contra h
    exact hzU ⟨(face_nextDart M z).trans hz,
      fun b hb e => by_contra fun hbn => hno z hz h b hb hbn e⟩
  by_cases hU : ∃ z, z ∈ U
  · obtain ⟨z, hz⟩ := hU
    have hK : MapsTo (nextDart M) U U := fun w hw => by
      by_contra hwn
      have e := alt w hw.1 hwn
      have e2 : nextDart M (nextDart M w) = w :=
        hw.2 _ (by rw [face_nextDart, face_nextDart, hw.1]) e.symm
      exact nextDart_nextDart_ne (hw.1.symm ▸ h3) e2
    exact hne ((mem_of_mapsTo_nextDart hK hz (ha'.trans hz.1.symm)).2 a ha hvert)
  · push Not at hU
    let K : Set D := {z | M.face z = g ∧ (M.vert z = M.vert a ∧
      M.vert (nextDart M z) = M.vert (nextDart M a) ∨
        M.vert z = M.vert (nextDart M a) ∧ M.vert (nextDart M z) = M.vert a)}
    have hK : MapsTo (nextDart M) K K := fun z hz => by
      refine ⟨(face_nextDart M z).trans hz.1, ?_⟩
      rw [← alt z hz.1 (hU _)]
      rcases hz.2 with ⟨e, e'⟩ | ⟨e, e'⟩
      · exact .inr ⟨e', e⟩
      · exact .inl ⟨e', e⟩
    have hsub : faceVertices M g ⊆ {M.vert a, M.vert (nextDart M a)} := by
      rintro _ ⟨b, hb, rfl⟩
      rcases (mem_of_mapsTo_nextDart hK ⟨ha, .inl ⟨rfl, rfl⟩⟩ (hb.trans ha.symm)).2 with
        ⟨e, -⟩ | ⟨e, -⟩
      · exact .inl e
      · exact .inr e
    have h1 := Set.ncard_le_ncard hsub
    have h2 : ({M.vert a, M.vert (nextDart M a)} : Set V).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    omega

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {q : ℕ}

/-- A vertex put on a layout keeps what the layout is joined to. -/
theorem Layout.IsJoinedTo.insertVertex {D' V' E' F' : Type t} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} {ι : D → D'} {d : D'} {Q : ℕ} {L : Layout σ M q}
    {L₂ : Layout σ M' Q} {X : Drawing.{s, t} σ} (hX : L.IsJoinedTo X)
    (h : M'.IsVertexErasure M ι d) (hpath : ∀ a, ∃ c ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      L.path a (c * t) = L₂.path (ι a) t) : L₂.IsJoinedTo X := by
  obtain ⟨o, base, hX⟩ := hX
  refine ⟨_, _, hX.trans (isJoined_eraseVertex (L := L₂) h o base
    (Δ := (L.exists_decomposition base).choose) fun a => ?_).symm⟩
  obtain ⟨c, hc, hx⟩ := hpath a
  refine ⟨c, hc, fun t ht => (L.drawing_arc o base a ?_).trans (hx t ht)⟩
  exact ⟨mul_nonneg hc.1.le ht.1, by nlinarith [ht.1, ht.2, hc.1, hc.2]⟩

/-- A layout with the same paths is joined to the same. -/
theorem Layout.IsJoinedTo.of_paths [Nonempty D] {L : Layout σ M q} {q' : ℕ} {L' : Layout σ M q'}
    {X : Drawing.{s, t} σ} (hX : L.IsJoinedTo X)
    (hpath : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, L'.path a t = L.path a t) : L'.IsJoinedTo X := by
  obtain ⟨o, base, hX⟩ := hX
  refine ⟨o, base, hX.trans ?_⟩
  exact L.isJoined_of_paths _ (fun a t ht => (L'.drawing_arc o base a ht).trans (hpath a t ht)) o

/-- Vertices put on edges leave no loops and give every face three vertices. -/
theorem Layout.exists_threeVertices [Nonempty D] (L : Layout σ M q) (X : Drawing.{s, t} σ)
    (hX : L.IsJoinedTo X) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (_ : Nonempty D')
      (M' : CombinatorialMapB D' V' E' F') (q' : ℕ) (L' : Layout σ M' q'),
      (∀ d, M'.vert d ≠ M'.vert (M'.flip d)) ∧ (∀ f, 3 ≤ (faceVertices M' f).ncard) ∧
        L'.IsJoinedTo X := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Fintype F := Fintype.ofFinite F
  induction hn : {d | M.vert d = M.vert (M.flip d)}.ncard +
      ∑ f : F, (3 - (faceVertices M f).ncard) using Nat.strong_induction_on
    generalizing D V E F q with
  | _ n ih =>
    by_cases hgood : (∀ d, M.vert d ≠ M.vert (M.flip d)) ∧ ∀ f, 3 ≤ (faceVertices M f).ncard
    · exact ⟨D, V, E, F, inferInstance, inferInstance, M, q, L, hgood.1, hgood.2, hX⟩
    -- the side on which a vertex is put
    obtain ⟨b, hb⟩ : ∃ b, M.vert b = M.vert (M.flip b) ∨
        (faceVertices M (M.face b)).ncard < 3 := by
      by_cases h1 : ∀ d, M.vert d ≠ M.vert (M.flip d)
      · obtain ⟨g, hg⟩ := not_forall.1 fun h2 => hgood ⟨h1, h2⟩
        obtain ⟨b, rfl⟩ := M.face_surjective g
        exact ⟨b, .inr (not_le.1 hg)⟩
      · push Not at h1
        exact h1.imp fun b => .inl
    obtain ⟨V₂, E₂, F₂, M₂, h, L₂, hflip, -, hpath, -⟩ := L.exists_insertVertex b (u := 1 / 2)
      ⟨by norm_num, by norm_num⟩ (Q := 2 * q) (Nat.mul_pos two_pos L.parts_pos) fit_half
    obtain ⟨hflipf, hd, hflipa, hnexta, -, -⟩ := insertVertex_steps h hflip
    have : Finite F₂ := Finite.of_surjective _ M₂.face_surjective
    have : Fintype F₂ := Fintype.ofFinite F₂
    have : Finite V₂ := Finite.of_surjective _ M₂.vert_surjective
    refine ih _ ?_ L₂ (hX.insertVertex h hpath) inferInstance inferInstance rfl
    have hold : ∀ a, M₂.vert (Sum.inl a) ≠ M₂.vert (Sum.inr false) := fun a e => by
      have h1 : h.vertMap (M.vert a) ∈ range h.vertMap := ⟨_, rfl⟩
      rw [h.range_vertMap, h.vertMap_vert, e] at h1
      exact h1 rfl
    have hnew : M₂.vert (Sum.inr true) = M₂.vert (Sum.inr false) := by
      rw [← hd, M₂.vert_rot_eq]
    have hloops : {z | M₂.vert z = M₂.vert (M₂.flip z)} ⊆
        Sum.inl '' ({d | M.vert d = M.vert (M.flip d)} \ {b}) := by
      rintro (a | (_ | _)) hz <;> simp only [mem_ofPred_eq] at hz
      · rw [hflipa] at hz
        split_ifs at hz with h1 h2
        · exact absurd (hz.trans hnew) (hold _)
        · exact absurd hz (hold _)
        · exact ⟨a, ⟨(h.vert_eq_iff a (M.flip a)).2 hz, h1⟩, rfl⟩
      · rw [hflipf] at hz
        exact absurd hz.symm (hold _)
      · have hft : M₂.flip (Sum.inr true) = Sum.inl b := by rw [← hflip, M₂.flip_flip]
        rw [hft, hnew] at hz
        exact absurd hz.symm (hold _)
    -- the vertices of a face stay and the face of `b` gets one more
    let φ : V → V₂ := fun v => M₂.vert (Sum.inl (Function.surjInv M.vert_surjective v))
    have hφi : Function.Injective φ := fun v w e => by
      rw [← Function.surjInv_eq M.vert_surjective v, ← Function.surjInv_eq M.vert_surjective w]
      exact (h.vert_eq_iff _ _).2 e
    have hφ : ∀ a, φ (M.vert a) = M₂.vert (Sum.inl a) := fun a =>
      (h.vert_eq_iff _ _).1 (Function.surjInv_eq M.vert_surjective _)
    have himage : ∀ f, φ '' faceVertices M f ⊆ faceVertices M₂ (h.faceEquiv f) := by
      rintro f _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨Sum.inl a, (h.faceEquiv_face a).symm.trans (congrArg _ ha), (hφ a).symm⟩
    have hmono : ∀ f, (faceVertices M f).ncard ≤ (faceVertices M₂ (h.faceEquiv f)).ncard :=
      fun f => (Set.ncard_image_of_injective _ hφi).symm.le.trans (Set.ncard_le_ncard (himage f))
    have hplus : (faceVertices M (M.face b)).ncard <
        (faceVertices M₂ (h.faceEquiv (M.face b))).ncard := by
      refine (Set.ncard_image_of_injective _ hφi).symm.le.trans_lt (Set.ncard_lt_ncard
        ⟨himage _, fun hsub => ?_⟩)
      have hfb : M₂.face (Sum.inr false) = h.faceEquiv (M.face b) := by
        have := face_nextDart M₂ (Sum.inl b)
        rw [hnexta, if_pos rfl, ← h.faceEquiv_face] at this
        exact this
      obtain ⟨_, ⟨a, -, rfl⟩, e⟩ := hsub ⟨_, hfb, rfl⟩
      exact hold a ((hφ a).symm.trans e)
    have hl₀ : {z | M₂.vert z = M₂.vert (M₂.flip z)}.ncard ≤
        ({d | M.vert d = M.vert (M.flip d)} \ {b}).ncard :=
      (Set.ncard_le_ncard hloops).trans (Set.ncard_image_le (Set.toFinite _))
    have hle : ({d | M.vert d = M.vert (M.flip d)} \ {b}).ncard ≤
        {d | M.vert d = M.vert (M.flip d)}.ncard := Set.ncard_le_ncard sdiff_subset
    rw [← hn, ← Equiv.sum_comp h.faceEquiv fun f => 3 - (faceVertices M₂ f).ncard]
    have hsum : ∑ f : F, (3 - (faceVertices M₂ (h.faceEquiv f)).ncard) ≤
        ∑ f : F, (3 - (faceVertices M f).ncard) :=
      Finset.sum_le_sum fun f _ => Nat.sub_le_sub_left (hmono f) 3
    rcases hb with hb | hb
    · have hlt := Set.ncard_sdiff_singleton_lt_of_mem
        (show b ∈ {d | M.vert d = M.vert (M.flip d)} from hb)
      omega
    · have hlt : ∑ f : F, (3 - (faceVertices M₂ (h.faceEquiv f)).ncard) <
          ∑ f : F, (3 - (faceVertices M f).ncard) :=
        Finset.sum_lt_sum (fun f _ => Nat.sub_le_sub_left (hmono f) 3)
          ⟨M.face b, Finset.mem_univ _, by omega⟩
      omega

/-- Ears cut off separate the vertices of every face. -/
theorem Layout.exists_separated [Nonempty D] (L : Layout σ M q) (X : Drawing.{s, t} σ)
    (hX : L.IsJoinedTo X) (hloop : ∀ d, M.vert d ≠ M.vert (M.flip d))
    (h3 : ∀ f, 3 ≤ (faceVertices M f).ncard) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (_ : Nonempty D')
      (M' : CombinatorialMapB D' V' E' F') (q' : ℕ) (L' : Layout σ M' q'),
      (∀ f, InjOn M'.vert {d | M'.face d = f}) ∧
        (∀ d, nextDart M' (nextDart M' d) ≠ d) ∧ L'.IsJoinedTo X := by
  classical
  induction hn : {p : D × D | p.1 ≠ p.2 ∧ M.face p.1 = M.face p.2 ∧
      M.vert p.1 = M.vert p.2}.ncard using Nat.strong_induction_on generalizing D V E F q with
  | _ n ih =>
    by_cases hgood : ∀ f, InjOn M.vert {d | M.face d = f}
    · exact ⟨D, V, E, F, inferInstance, inferInstance, M, q, L, hgood,
        fun d => nextDart_nextDart_ne (h3 _), hX⟩
    simp only [InjOn, mem_ofPred_eq, not_forall] at hgood
    obtain ⟨g, a, ha, a', ha', hvert, hne⟩ := hgood
    have hloop' : ∀ d, M.vert d ≠ M.vert (nextDart M d) := fun d => by
      rw [vert_nextDart]; exact hloop d
    obtain ⟨x, hx, hv, w, hw, hwi, hwv⟩ := exists_ear (h3 g) ha ha' hne hvert
    set i := nextDart M x with hi
    set y := nextDart M i with hy
    have hyg : M.face y = g := by rw [hy, hi, face_nextDart, face_nextDart, hx]
    obtain ⟨V₂, E₂, F₂, M₂, h, L₂, hflip, hnext, hnext', hpath⟩ :=
      L.exists_chord (hx.trans hyg.symm) hv
    -- the chord is joined with its end as first side
    have hX₂ : L₂.IsJoinedTo X := by
      obtain ⟨o, base, hX⟩ := hX
      let base₁ : {b : F → D // ∀ f, M.face (b f) = f} :=
        ⟨Function.update base.1 g y, fun f => by
          by_cases hf : f = g
          · rw [hf, Function.update_self, hyg]
          · rw [Function.update_of_ne hf, base.2]⟩
      have h1 : IsJoined (L.drawing o base) (L.drawing o base₁) := by
        refine L.isJoined_firstSide o base base₁ (g := g) (y := y) rfl (.inr (.inr ?_))
        by_contra hno
        push Not at hno
        have hsub : faceVertices M g ⊆ {M.vert (base.1 g), M.vert y} := by
          rintro _ ⟨z, hz, rfl⟩
          by_cases e : M.vert (base.1 g) = M.vert z
          · exact .inl e.symm
          · exact .inr (hno z hz e)
        have := (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le _ _).trans
          (by rw [Set.ncard_singleton] : _ ≤ 2))
        have := h3 g
        omega
      let o₂ := extendOrientation h hflip o
      have hc : (_root_.StringNet.exists_next_eq h).choose = y :=
        h.injective ((_root_.StringNet.exists_next_eq h).choose_spec.trans hnext)
      have hg : h.faceMap (M₂.face (Sum.inr false)) = g := by
        rw [← _root_.StringNet.face_choose_next h, hc, hyg]
      exact ⟨_, _, (hX.trans h1).trans (isJoined_eraseEdge (L := L₂) (L' := L) h o₂ base₁
        (by rw [hg, hc]; simp [base₁])
        fun a t ht => (hpath a t ht).symm).symm⟩
    -- the ear is a triangle
    have hxi : M.vert x ≠ M.vert i := hloop' x
    have hiy : M.vert i ≠ M.vert y := hloop' i
    have hinj : Function.Injective (nextDart M₂) := (M₂.rot⁻¹ * M₂.flip).injective
    have hnext'' : nextDart M₂ (M₂.flip (Sum.inr false)) = Sum.inl x := hflip.symm ▸ hnext'
    have hxn : nextDart M₂ (Sum.inl x) = Sum.inl i := by
      have e := nextDart_eraseEdge h x
      split_ifs at e with h1 h2
      · rw [hnext''] at e
        exact absurd (congrArg M.vert (Sum.inl_injective e)) hxi.symm
      · rw [hnext] at e
        exact absurd (congrArg M.vert (Sum.inl_injective e)) hiy
      · exact e.symm
    have hin : nextDart M₂ (Sum.inl i) = Sum.inr true := by
      have e := nextDart_eraseEdge h i
      split_ifs at e with h1 h2
      · rw [hnext''] at e
        exact absurd (congrArg M.vert (Sum.inl_injective e)) hv.symm
      · rw [h2, hflip]
      · exact absurd (hinj (e.symm.trans hnext.symm)) Sum.inl_ne_inr
    have hT : ∀ z, M₂.face z = M₂.face (Sum.inr true) →
        z ∈ ({Sum.inr true, Sum.inl x, Sum.inl i} : Set (D ⊕ Bool)) := fun z hz => by
      refine mem_of_mapsTo_nextDart ?_ (.inl rfl) hz
      rintro _ (rfl | rfl | rfl)
      · exact .inr (.inl hnext')
      · exact .inr (.inr hxn)
      · exact .inl hin
    have hTx : M₂.face (Sum.inl x) = M₂.face (Sum.inr true) := by
      rw [← hnext', face_nextDart]
    have hTi : M₂.face (Sum.inl i) = M₂.face (Sum.inr true) := by
      rw [← hxn, face_nextDart, hTx]
    have hdT : M₂.face (Sum.inr false) ≠ M₂.face (Sum.inr true) := hflip ▸ h.face_ne
    have hvd : M₂.vert (Sum.inr false) = M₂.vert (Sum.inl x) := by
      rw [← hnext', vert_nextDart, ← hflip, M₂.flip_flip]
    have hvt : M₂.vert (Sum.inr true) = M₂.vert (Sum.inl y) := by
      rw [← hnext, vert_nextDart, hflip]
    let ρ : D ⊕ Bool → D := Sum.elim id fun z => bif z then y else x
    have hρv : ∀ z, M₂.vert z = M₂.vert (Sum.inl (ρ z)) := by
      rintro (a | (_ | _))
      · rfl
      · exact hvd
      · exact hvt
    have hρf : ∀ z, h.faceMap (M₂.face z) = M.face (ρ z) := by
      rintro (a | (_ | _))
      · exact h.faceMap_face a
      · show _ = M.face x
        rw [hx, ← hyg, ← h.faceMap_face, ← hnext, face_nextDart]
      · show _ = M.face y
        rw [hyg, ← hx, ← h.faceMap_face, hTx]
    -- no loop
    have hloop₂ : ∀ z, M₂.vert z ≠ M₂.vert (M₂.flip z) := by
      rintro (a | (_ | _)) e
      · rw [← h.flip_apply, ← h.vert_eq_iff] at e
        exact hloop a e
      · exact h.vert_ne e
      · rw [← hflip, M₂.flip_flip] at e
        exact h.vert_ne e.symm
    -- three vertices in every face
    let φ : V → V₂ := fun v => M₂.vert (Sum.inl (Function.surjInv M.vert_surjective v))
    have hφi : Function.Injective φ := fun v w e => by
      rw [← Function.surjInv_eq M.vert_surjective v, ← Function.surjInv_eq M.vert_surjective w]
      exact (h.vert_eq_iff _ _).2 e
    have hφ : ∀ a, φ (M.vert a) = M₂.vert (Sum.inl a) := fun a =>
      (h.vert_eq_iff _ _).1 (Function.surjInv_eq M.vert_surjective _)
    have : Finite V₂ := Finite.of_surjective _ M₂.vert_surjective
    have h3₂ : ∀ f, 3 ≤ (faceVertices M₂ f).ncard := by
      intro f
      by_cases hf : f = M₂.face (Sum.inr true)
      · subst hf
        refine (Set.two_lt_ncard_iff (Set.toFinite _)).2 ⟨_, _, _, ⟨Sum.inl x, hTx, rfl⟩,
          ⟨Sum.inl i, hTi, rfl⟩, ⟨Sum.inr true, rfl, rfl⟩, ?_, ?_, ?_⟩
        · rw [Ne, ← h.vert_eq_iff]; exact hxi
        · rw [hvt, Ne, ← h.vert_eq_iff]; exact hv
        · rw [hvt, Ne, ← h.vert_eq_iff]; exact hiy
      refine (h3 (h.faceMap f)).trans ((Set.ncard_image_of_injective _ hφi).symm.le.trans
        (Set.ncard_le_ncard ?_))
      have key : ∀ c, M.face c = h.faceMap f → c ≠ i → M₂.vert (Sum.inl c) ∈ faceVertices M₂ f := by
        intro c hc hci
        rw [← h.faceMap_face, h.faceMap_eq_iff, hflip] at hc
        rcases hc with hc | ⟨hc | hc, hf' | hf'⟩
        · exact ⟨_, hc, rfl⟩
        · exact ⟨_, hc.trans hf'.symm, rfl⟩
        · exact absurd hf' hf
        · rcases hT _ hc with e | e | e
          · exact absurd e Sum.inl_ne_inr
          · rw [e, ← hvd]; exact ⟨_, hf'.symm, rfl⟩
          · exact absurd (Sum.inl_injective e) hci
        · exact absurd hf' hf
      rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      rw [hφ]
      by_cases hci : c = i
      · subst hci
        rw [(h.vert_eq_iff i w).1 hwv.symm]
        refine key w ?_ hwi
        rw [← show M.face i = h.faceMap f from hc, hw, hi, face_nextDart, hx]
      · exact key c hc hci
    refine ih _ ?_ L₂ hX₂ hloop₂ h3₂ rfl
    -- the repetitions become fewer
    rw [← hn]
    have hρT : ∀ z z', M₂.face z ≠ M₂.face (Sum.inr true) →
        M₂.face z' ≠ M₂.face (Sum.inr true) → ρ z = ρ z' → z = z' := by
      rintro (a | (_ | _)) (a' | (_ | _)) hz hz' e <;>
        simp only [ρ, Sum.elim_inl, Sum.elim_inr, id, cond_false, cond_true] at e <;>
        first
          | rfl
          | exact congrArg _ e
          | exact absurd rfl hz
          | exact absurd rfl hz'
          | exact absurd ((congrArg (fun c => M₂.face (Sum.inl c)) e).trans hTx) hz
          | exact absurd ((congrArg (fun c => M₂.face (Sum.inl c)) e.symm).trans hTx) hz'
    have hpair : ∀ z z', z ≠ z' → M₂.face z = M₂.face z' → M₂.vert z = M₂.vert z' →
        M₂.face z ≠ M₂.face (Sum.inr true) := by
      intro z z' hne' hf hv' e
      rw [hρv z, hρv z', ← h.vert_eq_iff] at hv'
      rcases hT z e with rfl | rfl | rfl <;> rcases hT z' (hf.symm.trans e) with rfl | rfl | rfl <;>
        simp only [ρ, Sum.elim_inl, Sum.elim_inr, id, cond_true] at hv' <;>
        first
          | exact hne' rfl
          | exact hv hv'
          | exact hv hv'.symm
          | exact hxi hv'
          | exact hxi hv'.symm
          | exact hiy hv'
          | exact hiy hv'.symm
    refine lt_of_le_of_lt (Set.ncard_le_ncard_of_injOn (t := _ \ {((i, w) : D × D)})
      (Prod.map ρ ρ) ?_ ?_) (Set.ncard_sdiff_singleton_lt_of_mem
        (show (i, w) ∈ {p : D × D | p.1 ≠ p.2 ∧ M.face p.1 = M.face p.2 ∧
            M.vert p.1 = M.vert p.2} from
          ⟨hwi.symm, by rw [hw, hi, face_nextDart, hx], hwv.symm⟩))
    · rintro ⟨z, z'⟩ ⟨hne', hf, hv'⟩
      have hz := hpair z z' hne' hf hv'
      have hz' : M₂.face z' ≠ M₂.face (Sum.inr true) := hf ▸ hz
      refine ⟨⟨fun e => hne' (hρT z z' hz hz' e), ?_, ?_⟩, fun e => ?_⟩
      · show M.face (ρ z) = M.face (ρ z')
        rw [← hρf, ← hρf, hf]
      · show M.vert (ρ z) = M.vert (ρ z')
        rw [h.vert_eq_iff, ← hρv, ← hρv]; exact hv'
      · have e1 : ρ z = i := congrArg Prod.fst e
        rcases z with a | (_ | _)
        · exact hz ((congrArg (fun c => M₂.face (Sum.inl c)) e1).trans hTi)
        · exact hxi (congrArg M.vert e1)
        · exact hz rfl
    · rintro ⟨z, z'⟩ ⟨hne', hf, hv'⟩ ⟨u, u'⟩ ⟨hne'', hf', hv''⟩ e
      have hz := hpair z z' hne' hf hv'
      have hu := hpair u u' hne'' hf' hv''
      exact Prod.ext (hρT z u hz hu (congrArg Prod.fst e))
        (hρT z' u' (hf ▸ hz) (hf' ▸ hu) (congrArg Prod.snd e))

/-- Every drawing of a layout is joined to a straight layout with distinct vertices in each
face. -/
theorem Layout.exists_regular [Nonempty D] (L : Layout σ M q) (X : Drawing.{s, t} σ)
    (hX : L.IsJoinedTo X) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (_ : Nonempty D')
      (M' : CombinatorialMapB D' V' E' F') (L' : Layout σ M' 1),
      (∀ f, InjOn M'.vert {d | M'.face d = f}) ∧ L'.IsJoinedTo X := by
  obtain ⟨D₁, V₁, E₁, F₁, _, _, M₁, q₁, L₁, hloop, h3, h1⟩ := L.exists_threeVertices X hX
  obtain ⟨D', V', E', F', _, _, M', q', L', hinj, hne, h2⟩ := L₁.exists_separated X h1 hloop h3
  obtain ⟨pos, hP⟩ := exists_polygons_one M' hne
  obtain ⟨L'', -, hp⟩ := L'.exists_recharge one_pos pos hP
  exact ⟨D', V', E', F', inferInstance, inferInstance, M', L'', hinj, h2.of_paths hp⟩

end BordismPresentation.StringNets
