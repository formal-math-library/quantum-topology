/-
The code of a vertex of the cube and its block in the cube.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Jumps
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexBase
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexMatrices

/-!
# The codes of the vertices

Deleting the first arcs of a set of strips, and then in the mirror those of further strips, gives
the code in which these strips are resolved.  It is nice without jumps, the other strips are strips
of it, and between its generators the cube of the code is its own cube.

## Main definitions

* `FloerAnalysis.Gadget.IsRigidBase`: the hypotheses on a code that deletion keeps.

## Main results

* `FloerAnalysis.Gadget.exists_step`: deleting one arc more.
* `FloerAnalysis.Gadget.exists_vertexCode_false`: deleting first arcs.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ}

/-- A nice code with a saturated basepoint in which a function on regions without jumps along one
family vanishes. -/
structure IsRigidBase (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4)) :
    Prop where
  /-- The basepoint lies in a union of regions. -/
  sat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P
  /-- The other regions are bigons and squares. -/
  faces : HasBigonSquareFaces edge P
  /-- Functions on regions without jumps along one family vanish. -/
  jumps : ∀ (c : Bool) (f : Fin m × ZMod 4 → ℤ), (∀ d, f (faceNext edge d) = f d) →
    (∀ d ∈ P, f d = 0) → (∀ d, endColour d = c → f (edge d) = f d) → f = 0

theorem IsRigidBase.four (h : IsRigidBase edge P) (hc : IsDartCode edge circ) (d : Fin m × ZMod 4)
    (hd : d ∉ P) : faceNext edge (faceNext edge (faceNext edge (faceNext edge d))) = d := by
  have e : IsPeriodicPt (faceNext edge) 4 d := by
    rw [isPeriodicPt_iff_minimalPeriod_dvd, ← CodeDarts.card_faceOf hc.edge_edge]
    rcases h.faces d hd with e | e <;> rw [e]
    norm_num
  exact e

theorem IsRigidBase.isBinary (h : IsRigidBase edge P) : IsBinary hc P :=
  isBinary_of_nice h.faces h.jumps

/-- **The mirror keeps these hypotheses.** -/
theorem IsRigidBase.mirror (h : IsRigidBase edge P) (hc : IsDartCode edge circ) :
    IsRigidBase (mirrorEdge edge) (mirrorBase P) := by
  refine ⟨faceNext_mem_mirrorBase hc h.sat, (hasBigonSquareFaces_mirror hc.edge_edge).2 h.faces,
    fun c f hf hz hj => ?_⟩
  have hg : ∀ d, f (mirrorCorner (faceNext edge d)) = f (mirrorCorner d) := fun d => by
    rw [← hf (mirrorCorner (faceNext edge d)), faceNext_mirrorEdge hc.edge_edge]
  have hcross : ∀ d, mirrorCorner (faceNext edge d) = mirrorEnd (edge d) := fun d => by
    refine Prod.ext rfl ?_
    show -((edge d).2 - 1) - 1 = -(edge d).2
    ring
  have h0 := h.jumps c (f ∘ mirrorCorner) hg
    (fun d hd => hz _ (mem_mirrorBase.2 (by rwa [mirrorCorner_mirrorCorner]))) fun d hd => by
      show f (mirrorCorner (edge d)) = f (mirrorCorner d)
      rw [← hg d, ← hg (edge d), hcross, hcross, hc.edge_edge,
        ← hj (mirrorEnd d) (by rwa [endColour_mirrorEnd]), mirrorEdge, mirrorEnd_mirrorEnd]
  funext d
  simpa using congrFun h0 (mirrorCorner d)

/-- Equal codes have equal matrices. -/
theorem countMatrix_congr {edge' : Fin m × ZMod 4 → Fin m × ZMod 4}
    {P' : Finset (Fin m × ZMod 4)} {hc' : IsDartCode edge' circ} (he : edge' = edge)
    (hP : P' = P) : countMatrix hc' P' = countMatrix hc P := by
  subst he hP
  rfl

/-- A strip with the same numbers has the same change of basis. -/
theorem changeBasis_congr {o : Fin m × ZMod 4} {L k k' N : ℕ} (hk : k' = k)
    (h : IsStrip hc o P L k' N) (h' : IsStrip hc o P L k N) :
    changeBasis h = changeBasis h' := by
  subst hk
  rfl

variable {ι : Type*} {o : ι → Fin m × ZMod 4} {L k N : ι → ℕ}
  (h : ∀ j, IsStrip hc (o j) P (L j) (k j) (N j))
  (hdist : Injective fun j => circ ((o j).1, false))

include h hdist

/-- A numbering of the crossings outside the first arcs of a set of strips keeps the crossings of
the other strips. -/
theorem pt_mem_range {T : Finset ι} {j : ι} (hj : j ∉ T) {m₁ : ℕ} {e : Fin m₁ → Fin m}
    (hr : Set.range e = outsideArcs hc o k T) (n : ℕ) : pt hc (o j) n ∈ Set.range e := by
  rw [hr]
  exact fun i hi => (h i).pt_mem_outsideArc (h j) (hdist.ne fun e : i = j => hj (e ▸ hi)) n

/-- One arc more: deleting the first arcs of `T` and of a further strip is deleting those of `T`
and then the first arc of the strip that is left of it. -/
theorem exists_step [DecidableEq ι] (hgood : IsRigidBase edge P) {T : Finset ι} {j : ι} (hj : j ∉ T)
    {m₂ : ℕ} {e : Fin m₂ → Fin m} (he : Injective e) (hR : MeetsCircles circ (Set.range e))
    (hr : Set.range e = outsideArcs hc o k (insert j T))
    (hgood₁ : ∀ {m₁ : ℕ} (e₁ : Fin m₁ → Fin m) (_ : Injective e₁)
      (hR₁ : MeetsCircles circ (Set.range e₁)), Set.range e₁ = outsideArcs hc o k T →
        IsRigidBase (deleteEdge e₁ hR₁ (hc := hc)) (deleteBase hc e₁ P)) :
    ∃ (m₁ : ℕ) (e₁ : Fin m₁ → Fin m) (e₂ : Fin m₂ → Fin m₁) (he₁ : Injective e₁)
      (hR₁ : MeetsCircles circ (Set.range e₁)) (o₁ : Fin m₁ × ZMod 4)
      (_ : IsStrip (isDartCode_deleteEdge (hc := hc) e₁ hR₁ he₁) o₁ (deleteBase hc e₁ P) (L j)
        (k j) (N j))
      (hd₂ : IsDeletable (isDartCode_deleteEdge (hc := hc) e₁ hR₁ he₁) (Set.range e₂)
        (deleteBase hc e₁ P)),
      e = e₁ ∘ e₂ ∧ Injective e₂ ∧ Set.range e₁ = outsideArcs hc o k T ∧
      (∀ n, e₁ (pt (isDartCode_deleteEdge (hc := hc) e₁ hR₁ he₁) o₁ n) = pt hc (o j) n) ∧
      Set.range e₂ = outsideArc (isDartCode_deleteEdge (hc := hc) e₁ hR₁ he₁) o₁ (k j) ∧
      deleteEdge e₂ hd₂.meets (hc := isDartCode_deleteEdge (hc := hc) e₁ hR₁ he₁) =
        deleteEdge e hR (hc := hc) ∧
      deleteBase (isDartCode_deleteEdge (hc := hc) e₁ hR₁ he₁) e₂ (deleteBase hc e₁ P) =
        deleteBase hc e P := by
  classical
  have hdel : ∀ (T : Finset ι) {m₁ : ℕ} {e : Fin m₁ → Fin m},
      MeetsCircles circ (Set.range e) → Set.range e = outsideArcs hc o k T →
        IsDeletable hc (Set.range e) P := fun T _ e hR hr => by
    rw [hr] at hR ⊢
    exact isDeletable_outsideArcs h hdist hR hgood.sat (hgood.four hc)
  have hsub : Set.range e ⊆ outsideArcs hc o k T :=
    hr ▸ outsideArcs_anti (subset_insert j T)
  obtain ⟨m₁, e₁, he₁, hr₁⟩ : ∃ (m₁ : ℕ) (e₁ : Fin m₁ → Fin m),
      Injective e₁ ∧ Set.range e₁ = outsideArcs hc o k T :=
    ⟨_, Subtype.val ∘ (Fintype.equivFin (outsideArcs hc o k T)).symm,
      Subtype.val_injective.comp (Equiv.injective _),
      by rw [EquivLike.range_comp, Subtype.range_coe]⟩
  have hR₁ : MeetsCircles circ (Set.range e₁) := hr₁ ▸ hR.mono hsub
  choose e₂ he₂' using fun q : Fin m₂ => show e q ∈ Set.range e₁ from hr₁ ▸ hsub ⟨q, rfl⟩
  obtain rfl : e = e₁ ∘ e₂ := funext fun q => (he₂' q).symm
  have he₂ : Injective e₂ := he.of_comp
  have hgood₁' := hgood₁ e₁ he₁ hR₁ hr₁
  set hc₁ := isDartCode_deleteEdge (hc := hc) e₁ hR₁ he₁
  have hd₁ := hdel T hR₁ hr₁
  have hd := hdel _ hR hr
  have hkeep := pt_mem_range h hdist hj hr₁
  obtain ⟨o₁, ho₁⟩ := exists_liftDart_eq (u := o j) (hkeep 0)
  have h₁ := IsStrip.persists (hR := hR₁) (hc' := hc₁) ho₁ hkeep (h j) he₁ hd₁
  have hpt := lift_pt (hR := hR₁) (hc' := hc₁) ho₁ hkeep
  have hR₂ := meetsCircles_of_comp hR
  have hr₂ : Set.range e₂ = outsideArc hc₁ o₁ (k j) := by
    ext q
    have e1 : q ∈ Set.range e₂ ↔ e₁ q ∈ outsideArcs hc o k (insert j T) := by
      rw [← hr, Set.range_comp, he₁.mem_set_image]
    rw [e1]
    constructor
    · intro hq i h1 h2 e
      exact hq j (mem_insert_self _ _) i h1 h2 (by rw [← e, hpt])
    · intro hq i hi
      rcases mem_insert.1 hi with rfl | hi
      · exact fun n h1 h2 e => hq n h1 h2 (he₁ ((hpt n).trans e))
      · exact (hr₁ ▸ (⟨q, rfl⟩ : e₁ q ∈ Set.range e₁) : e₁ q ∈ outsideArcs hc o k T) i hi
  have hd₂' : IsDeletable hc₁ (outsideArc hc₁ o₁ (k j)) (deleteBase hc e₁ P) :=
    h₁.isDeletable (hr₂ ▸ hR₂) hgood₁'.sat (hgood₁'.four hc₁)
  have hd₂ : IsDeletable hc₁ (Set.range e₂) (deleteBase hc e₁ P) := by rwa [hr₂]
  have hedge : deleteEdge e₂ hd₂.meets (hc := hc₁) = deleteEdge (e₁ ∘ e₂) hR (hc := hc) :=
    funext (deleteEdge_deleteEdge hR₁ he₁ hd₂.meets he₂)
  have hbase : deleteBase hc₁ e₂ (deleteBase hc e₁ P) = deleteBase hc (e₁ ∘ e₂) P := by
    refine deleteBase_deleteBase he₁ he₂ hd₁ hd hd₂ fun d hcol hp hq => ?_
    rw [hr] at hp hq
    refine notMem_deleteBase h (fun i hi => hdist.ne fun e : i = j => hj (e ▸ hi)) he₁ hr₁ hd₁
      hcol (fun hp' => hp fun i hi => ?_) (hq j (mem_insert_self _ _))
    rcases mem_insert.1 hi with rfl | hi
    · exact hp'
    · exact (hr₁ ▸ (⟨d.1, rfl⟩ : (liftDart e₁ d).1 ∈ Set.range e₁) :
        (liftDart e₁ d).1 ∈ outsideArcs hc o k T) i hi
  exact ⟨m₁, e₁, e₂, he₁, hR₁, o₁, h₁, hd₂, rfl, he₂, hr₁, hpt, hr₂, hedge, hbase⟩

/-- **Deleting the first arcs of a set of strips** keeps the hypotheses, and the matrix of the
smaller code is that of the code in the basis changed at these strips. -/
theorem rigid_and_submatrix (hgood : IsRigidBase edge P) :
    ∀ (T : Finset ι) {m₁ : ℕ} (e : Fin m₁ → Fin m) (he : Injective e)
      (hR : MeetsCircles circ (Set.range e)), Set.range e = outsideArcs hc o k T →
      IsRigidBase (deleteEdge e hR (hc := hc)) (deleteBase hc e P) ∧
        (countMatrix hc P * changeBasisAll h hdist T).submatrix (liftGen he) (liftGen he) =
          countMatrix (isDartCode_deleteEdge (hc := hc) e hR he) (deleteBase hc e P) := by
  classical
  have hdel : ∀ (T : Finset ι) {m₁ : ℕ} {e : Fin m₁ → Fin m},
      MeetsCircles circ (Set.range e) → Set.range e = outsideArcs hc o k T →
        IsDeletable hc (Set.range e) P := fun T _ e hR hr => by
    rw [hr] at hR ⊢
    exact isDeletable_outsideArcs h hdist hR hgood.sat (hgood.four hc)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro m₁ e he hR hr
    have hd := hdel ∅ hR hr
    have hall : ∀ p, p ∈ Set.range e := fun p => by rw [hr]; simp [outsideArcs]
    refine ⟨⟨faceNext_mem_deleteBase hd.meets he, hd.hasBigonSquareFaces_deleteEdge he,
      hd.eq_zero_of_jumps he hgood.jumps fun c G hG _ d =>
        hd.fill_faceNext hG d fun _ h' => absurd (hall _) h'⟩, ?_⟩
    ext x y
    simp only [changeBasisAll, noncommProd_empty, Matrix.mul_one, Matrix.submatrix_apply,
      countMatrix]
    rw [hd.ncard_indexOne_deleteEdge he]
    congr 2
    ext D
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      exact ⟨⟨fun d _ => h1 d, fun d _ _ => h1 d, fun x _ hx => absurd (hall _) hx,
        fun x hx _ => h2 x hx⟩, h3, h4, h5⟩
    · rintro ⟨hD, h3, h4, h5⟩
      exact ⟨⟨fun d => by cases hcol : endColour d
                          exacts [hD.kept d hcol (hall _), hD.upper d hcol],
        fun d hd' => hD.apply_of_mem hd hd', h3⟩, h4, h5⟩
  | insert j T hj ih =>
    intro m₂ e he hR hr
    obtain ⟨m₁, e₁, e₂, he₁, hR₁, o₁, h₁, hd₂, rfl, he₂, hr₁, hpt, hr₂, hedge, hbase⟩ :=
      exists_step h hdist hgood hj he hR hr fun e₁ he₁ hR₁ hr₁ => (ih e₁ he₁ hR₁ hr₁).1
    obtain ⟨hgood₁, hM₁⟩ := ih e₁ he₁ hR₁ hr₁
    set hc₁ := isDartCode_deleteEdge (hc := hc) e₁ hR₁ he₁
    have hd₂' : IsDeletable hc₁ (outsideArc hc₁ o₁ (k j)) (deleteBase hc e₁ P) := hr₂ ▸ hd₂
    have hgood₂ : IsRigidBase (deleteEdge e₂ hd₂.meets (hc := hc₁))
        (deleteBase hc₁ e₂ (deleteBase hc e₁ P)) :=
      ⟨faceNext_mem_deleteBase hd₂.meets he₂, hd₂.hasBigonSquareFaces_deleteEdge he₂,
        hd₂.eq_zero_of_jumps he₂ hgood₁.jumps (by
          rw [hr₂]
          exact h₁.fill_faceNext_of_jumps hd₂')⟩
    rw [hedge, hbase] at hgood₂
    refine ⟨hgood₂, ?_⟩
    have hlift : (liftGen he : Gen (fun p : Fin m₂ × Bool => circ ((e₁ ∘ e₂) p.1, p.2)) → _) =
        liftGen he₁ ∘ liftGen (circ := fun p : Fin m₁ × Bool => circ (e₁ p.1, p.2)) he₂ :=
      funext fun x => Subtype.ext (image_image (f := e₂) (g := e₁) (s := x.1)).symm
    rw [hlift, ← Matrix.submatrix_submatrix, changeBasisAll_insert h hdist hj,
      (commute_changeBasisAll h hdist hj).eq, ← Matrix.mul_assoc,
      submatrix_mul_of_right (liftGen_injective he₁), hM₁,
      changeBasis_submatrix he₁ (h j) h₁ hpt]
    · rw [← countMatrix_congr (hc := isDartCode_deleteEdge (hc := hc) (e₁ ∘ e₂) hR he)
        (hc' := isDartCode_deleteEdge (hc := hc₁) e₂ hd₂.meets he₂) hedge hbase]
      ext u v
      have hout : ∀ w : Gen (fun p : Fin m₂ × Bool => circ ((e₁ ∘ e₂) p.1, p.2)),
          ¬ InFirstArc h₁
            (liftGen (circ := fun p : Fin m₁ × Bool => circ (e₁ p.1, p.2)) he₂ w) := by
        intro w hw
        have hx := isAt_point h₁
          (liftGen (circ := fun p : Fin m₁ × Bool => circ (e₁ p.1, p.2)) he₂ w)
        have hsub := (mem_range_liftGen (circ := fun p : Fin m₁ × Bool => circ (e₁ p.1, p.2)) he₂).1
          (Set.mem_range_self w) ((hx.2 _ hx.1).2 rfl)
        rw [hr₂] at hsub
        exact hsub _ hw.1 hw.2 rfl
      have key := conj_apply_outside h₁ hd₂' hgood₁.isBinary (hout u) (hout v)
      rw [Matrix.mul_assoc, changeBasis, add_mul, one_mul, Matrix.add_apply, crossMatrix_mul_apply,
        dif_neg, add_zero] at key
      · rw [Matrix.submatrix_apply, changeBasis, key, countMatrix,
          hd₂.ncard_indexOne_deleteEdge he₂, hr₂]
        rfl
      · intro hs
        refine hout u ?_
        have := (h j).lt_left
        have := (h j).one_le
        simp only [InFirstArc, IsSource] at hs ⊢
        omega
    · intro z y hne
      simp only [mem_range_liftGen_iff he₁ h hr₁]
      intro i hi
      have hy := (mem_range_liftGen_iff he₁ h hr₁).1 ⟨y, rfl⟩ i hi
      rwa [InFirstArc, ← point_eq_of_changeBasis_ne_zero (h j) (h i)
        (hdist.ne fun e : j = i => hj (e ▸ hi)) hne]

/-- **Deleting first arcs**: the other strips are strips of the smaller code, and between its
generators the cube of the code is its cube. -/
theorem exists_vertexCode_false [Fintype ι] (hgood : IsRigidBase edge P) {T : Finset ι} {ι₁ : Type*}
    [Fintype ι₁] (f : ι₁ ↪ ι) (hf : ∀ i, f i ∉ T) (hf' : ∀ j, j ∉ T → ∃ i, f i = j) {m₁ : ℕ}
    {e : Fin m₁ → Fin m} (he : Injective e) (hR : MeetsCircles circ (Set.range e))
    (hr : Set.range e = outsideArcs hc o k T) :
    IsRigidBase (deleteEdge e hR (hc := hc)) (deleteBase hc e P) ∧
    ∃ (o₁ : ι₁ → Fin m₁ × ZMod 4) (h₁ : ∀ i, IsStrip (isDartCode_deleteEdge (hc := hc) e hR he)
        (o₁ i) (deleteBase hc e P) (L (f i)) (k (f i)) (N (f i)))
      (hdist₁ : Injective fun i => circ (e (o₁ i).1, false)),
      (∀ i n, liftDart e (pos (isDartCode_deleteEdge (hc := hc) e hR he) (o₁ i) n) =
        pos hc (o (f i)) n) ∧
      ∀ x y, cubeMatrix h hdist (liftGen he x) (liftGen he y) = cubeMatrix h₁ hdist₁ x y := by
  classical
  obtain ⟨hgood₁, hM⟩ := rigid_and_submatrix h hdist hgood T e he hR hr
  have hd : IsDeletable hc (Set.range e) P := by
    rw [hr] at hR ⊢
    exact isDeletable_outsideArcs h hdist hR hgood.sat (hgood.four hc)
  have hkeep : ∀ i n, pt hc (o (f i)) n ∈ Set.range e := fun i =>
    pt_mem_range h hdist (hf i) hr
  choose o₁ ho₁ using fun i => exists_liftDart_eq (u := o (f i)) (hkeep i 0)
  have hpos := fun i => lift_pos (hR := hR) (hc' := isDartCode_deleteEdge (hc := hc) e hR he)
    (ho₁ i) (hkeep i)
  have hdist₁ : Injective fun i => circ (e (o₁ i).1, false) := fun a b hab => f.injective <|
    hdist <| show circ ((o (f a)).1, false) = circ ((o (f b)).1, false) by
      rw [← ho₁ a, ← ho₁ b]; exact hab
  refine ⟨hgood₁, o₁, fun i => (h (f i)).persists (ho₁ i) (hkeep i) he hd, hdist₁, hpos,
    fun x y => ?_⟩
  set h₁ := fun i => IsStrip.persists (hR := hR)
    (hc' := isDartCode_deleteEdge (hc := hc) e hR he) (ho₁ i) (hkeep i) (h (f i)) he hd
  have hpt : ∀ i n, e (pt (isDartCode_deleteEdge (hc := hc) e hR he) (o₁ i) n) =
      pt hc (o (f i)) n := fun i n => congrArg Prod.fst (hpos i n)
  have hout : ∀ w, ∀ j ∈ T, cubePos h (liftGen he w) j = false := fun w j hj => by
    simpa [cubePos] using (mem_range_liftGen_iff he h hr).1 ⟨w, rfl⟩ j hj
  have hin : ∀ w i, cubePos h (liftGen he w) (f i) = cubePos h₁ w i := fun w i => by
    simp only [cubePos, inFirstArc_liftGen he (h (f i)) (h₁ i) (hpt i)]
  have hA : univ.filter (fun j => cubePos h (liftGen he x) j = true) =
      (univ.filter fun i => cubePos h₁ x i = true).map f := by
    ext j
    by_cases hj : j ∈ T
    · simp only [mem_filter, mem_univ, true_and, hout x j hj, mem_map]
      exact iff_of_false (by simp) fun ⟨i, _, hi⟩ => hf i (hi ▸ hj)
    · obtain ⟨i, rfl⟩ := hf' j hj
      simp [hin]
  have hB : univ.filter (fun j => cubePos h (liftGen he y) j = false) =
      T ∪ (univ.filter fun i => cubePos h₁ y i = false).map f := by
    ext j
    by_cases hj : j ∈ T
    · simp [hj, hout y j hj]
    · obtain ⟨i, rfl⟩ := hf' j hj
      simp [hj, hin]
  have hdisj : Disjoint T ((univ.filter fun i => cubePos h₁ y i = false).map f) :=
    disjoint_left.2 fun j hj hj' => by
      obtain ⟨i, -, rfl⟩ := mem_map.1 hj'
      exact hf i hj
  have hkeepRange : ∀ (s : Finset ι₁) a b, changeBasisAll h hdist (s.map f) a b ≠ 0 →
      (a ∈ Set.range (liftGen he) ↔ b ∈ Set.range (liftGen he)) := fun s a b =>
    mem_range_of_changeBasisAll_ne_zero he h hdist hr fun j hj hj' => by
      obtain ⟨i, -, rfl⟩ := mem_map.1 hj'
      exact hf i hj
  have hsplit : changeBasisAll h hdist (T ∪ (univ.filter fun i => cubePos h₁ y i = false).map f) =
      changeBasisAll h hdist T *
        changeBasisAll h hdist ((univ.filter fun i => cubePos h₁ y i = false).map f) :=
    noncommProd_union_of_disjoint hdisj _ _
  rw [cubeMatrix_apply, cubeMatrix_apply, hA, hB, hsplit]
  change ((_ * countMatrix hc P * (changeBasisAll h hdist T * _)).submatrix _ _) x y = _
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (countMatrix hc P),
    submatrix_mul_of_left (liftGen_injective he), submatrix_mul_of_right (liftGen_injective he),
    hM, changeBasisAll_submatrix he h hdist f h₁ hdist₁ hpt hr hf,
    changeBasisAll_submatrix he h hdist f h₁ hdist₁ hpt hr hf, Matrix.mul_assoc]
  · exact fun z w hne => (hkeepRange _ z _ hne).2 ⟨w, rfl⟩
  · exact fun z w hne => (hkeepRange _ _ w hne).1 ⟨z, rfl⟩

omit hdist

/-- The generators at the kept crossings have the chosen positions. -/
theorem subset_keptSet_iff {S : Finset ι} {s : ι → Bool} {x : Gen circ} :
    (x.1 : Set (Fin m)) ⊆ keptSet hc o L k S s ↔ ∀ j ∈ S, cubePos h x j = s j := by
  constructor
  · intro hsub j hj
    have hx := isAt_point (h j) x
    have hp := hsub ((hx.2 _ hx.1).2 rfl) j hj
    have := (h j).lt_right
    cases hs : s j
    · simp only [cubePos, decide_eq_false_iff_not]
      exact fun hfst => hp.1 hs _ hfst.1 hfst.2 rfl
    · rw [cubePos_eq_true_iff]
      by_contra hcon
      rw [InFirstArc, not_and_or, not_le, not_le] at hcon
      rcases Nat.eq_zero_or_pos (point (h j) x) with e | e
      · exact hp.2 hs (L j) (by omega) le_rfl (by rw [e, pt, pt, (h j).period]; rfl)
      · exact hp.2 hs _ (by omega) hx.1.le rfl
  · intro hpos p hp j hj
    have hx := isAt_point (h j) x
    have := (h j).lt_right
    have := (h j).lt_left
    refine ⟨fun hs i h1 h2 e => ?_, fun hs i h1 h2 e => ?_⟩
    · have hi := (hx.2 i (by omega)).1 (e ▸ hp)
      have := hpos j hj
      rw [hs] at this
      exact Bool.eq_false_iff.1 this ((cubePos_eq_true_iff h).2 ⟨hi ▸ h1, hi ▸ h2⟩)
    · have hin := hpos j hj
      rw [hs, cubePos_eq_true_iff] at hin
      rcases h2.eq_or_lt with rfl | h2
      · have hi := (hx.2 0 (h j).pos_pos).1 (by
          rw [pt, (h j).period] at e
          exact (show pt hc (o j) 0 = p from e) ▸ hp)
        exact absurd hin.1 (by omega)
      · have hi := (hx.2 i h2).1 (e ▸ hp)
        exact absurd hin.2 (by omega)

include hdist

/-- Without strips the cube is the matrix of counts. -/
theorem cubeMatrix_of_isEmpty [Fintype ι] [IsEmpty ι] :
    cubeMatrix h hdist = countMatrix hc P := by
  have e : changeBasisAll h hdist univ = 1 := by
    simp only [univ_eq_empty, changeBasisAll]
    exact noncommProd_empty _ _
  rw [cubeMatrix, e, Matrix.one_mul, Matrix.mul_one]

end FloerAnalysis.Gadget
