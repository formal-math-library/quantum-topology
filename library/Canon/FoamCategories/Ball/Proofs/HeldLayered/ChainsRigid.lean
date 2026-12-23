/-
Insides of chains with a closure are rigid in the lowest degree.
-/
import Canon.FoamCategories.Ball.Proofs.HeldLayered.ChainCircles
import Canon.FoamCategories.Ball.Proofs.HeldLayered.ClosureRigid
import Canon.FoamCategories.Ball.Proofs.HeldLayered.OuterClosure

/-!
# Rigidity of insides of chains

Two insides without crossings are `k` arcs and `l` loops, and as many arcs with the same starts
and `l'` loops, the end of arc `j` of the second being that of arc `τ j` of the first.  In every
completion colourings that agree outside give one pigment to each loop and to each of the `K`
classes of arcs under `τ`.  Closed outside by a path from the end of each arc of the first to its
start, they are `k + l` and `K + l'` circles, so maps are told by one pigment in the degree
`(1 - N) (K - k + l + l')`.

## Main results

* `FloerLinks.LocalMaps.exists_classColour`: the pigments of the classes.
* `FloerLinks.LocalMaps.isRigid_of_chainClosure`: **rigidity, from a closure.**
* `FloerLinks.LocalMaps.isRigid_of_innerChains`: **rigidity, where the arcs are nested.**
-/

noncomputable section

open GlFoam GlFoam.FoamBetween FoamCat Set Relation
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.TangleMaps
open FloerLinks.Locality

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N k l l' K : ℕ} {D D' E E' : GlFoam.DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ}

/-- A colouring of a completion gives each chain of the inside one pigment. -/
theorem exists_chainColour (C : InnerChains U D k l) (hA : AgreeOutside E E' U m')
    (hs : SameInside D E U m m') (hz : E.numCrossings = m') {r : E.State}
    {γ : Fin (E.resolution r).numEdges → Finset (Fin N)} (hγ : (E.resolution r).IsColouring γ) :
    ∃ g : Fin k ⊕ Fin l → Fin N, ∀ i (q : {e // InDisc D U e}),
      (E.resolution r).tail i = D.tail q.1 → (E.resolution r).head i = D.head q.1 →
        γ i = {g (C.name q)} := by
  obtain ⟨hU, -, hne, hu, -, hfit, -⟩ := id hA
  have seg : ∀ q : {e // InDisc D U e}, ∃ i, (E.resolution r).tail i = D.tail q.1 ∧
      (E.resolution r).head i = D.head q.1 ∧ (E.resolution r).thickness i = 1 := fun q => by
    obtain ⟨a, ha, ht, hh⟩ := exists_inDisc_of_sameInside hs q.2
    obtain ⟨i, it, ih, ith⟩ := exists_inner_of_inDisc hU.convex hne hu hfit hz r ha
    exact ⟨i, it.trans ht.symm, ih.trans hh.symm, ith⟩
  choose sg hsgt hsgh hsg1 using seg
  have step : ∀ q q', C.name q = C.name q' → γ (sg q) = γ (sg q') := fun q q' h => by
    have h' := C.chained q q' h
    clear h
    induction h' with
    | rel x y h =>
      refine colour_eq_of_head_eq_tail (not_isVertex_resolution hU hne hfit hz r _ ?_) hγ ?_
      · rw [hsgt]; exact y.2.1
      · rw [hsgh, hsgt, h]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  choose rep hrep using C.surjective
  have one : ∀ x, ∃ a, γ (sg (rep x)) = {a} := fun x =>
    Finset.card_eq_one.1 ((hγ.1 _).trans (hsg1 _))
  choose g hg using one
  refine ⟨g, fun i q ht hh => ?_⟩
  obtain rfl : i = sg q := PlaneWeb.eq_of_ends _ (by rw [ht, hh, hsgt, hsgh])
  rw [← hg]
  exact step _ _ (hrep _).symm

/-- At a point of the rim colourings that agree outside have the same pigments. -/
theorem colour_eq_at_rim (hrim : TouchesRimAtEnds D U) (hA : AgreeOutside E E' U m')
    (hs : SameInside D E U m m') (hz : E.numCrossings = m') (hz' : E'.numCrossings = m')
    {r : E.State} {r' : E'.State} (hr : SameOuter E E' m' r r')
    {γ : Fin (E.resolution r).numEdges → Finset (Fin N)}
    {γ' : Fin (E'.resolution r').numEdges → Finset (Fin N)}
    (hγ : (E.resolution r).IsColouring γ) (hγ' : (E'.resolution r').IsColouring γ')
    (ho : SameOuterColours U γ γ') {i : Fin (E.resolution r).numEdges}
    {i' : Fin (E'.resolution r').numEdges} (hi : i ∈ innerEdges U (E.resolution r))
    {x : ℝ × ℝ} (hxi : x ∉ interior U)
    (hx : x ∈ segment ℝ ((E.resolution r).tail i) ((E.resolution r).head i))
    (hx' : x ∈ segment ℝ ((E'.resolution r').tail i') ((E'.resolution r').head i')) :
    γ i = γ' i' := by
  obtain ⟨hU, -, hne, -, -, hfit, hfit', -⟩ := id hA
  obtain ⟨j, hj, hxj⟩ := exists_leaves_of_rim hU hne hrim hs hfit hz r hi hx hxi
  obtain ⟨j', jt, jh⟩ := exists_sameSegment (outerSegments_resolution_congr hA r r' hr) hj
  have hxU : x ∈ U := hU.convex.segment_subset hi.1 hi.2 hx
  rw [OneLine.colour_eq_through (isArcEnd_resolution hU hne hfit hz r) hγ hxU hxi hx hxj,
    OneLine.colour_eq_through (isArcEnd_resolution hU hne hfit' hz' r') hγ' hxU hxi hx'
      (e' := j') (by rwa [jt, jh]), ho j j' hj jt jh]

variable {C : InnerChains U D k l} {C' : InnerChains U D' k l'} {τ : Fin k → Fin k}
  {merge : Fin k → Fin K}

/-- The class of a chain of the first inside. -/
def classBottom (merge : Fin k → Fin K) (x : Fin k ⊕ Fin l) : Fin K ⊕ (Fin l ⊕ Fin l') :=
  Sum.elim (fun j => .inl (merge j)) (fun j => .inr (.inl j)) x

/-- The class of a chain of the second inside. -/
def classTop (merge : Fin k → Fin K) (x : Fin k ⊕ Fin l') : Fin K ⊕ (Fin l ⊕ Fin l') :=
  Sum.elim (fun j => .inl (merge j)) (fun j => .inr (.inr j)) x

/-- **Colourings that agree outside give each class one pigment.** -/
theorem exists_classColour (hm : D.numCrossings = m) (hm' : D'.numCrossings = m)
    (hrim : TouchesRimAtEnds D U) (hsrc : ∀ j, C'.source j = C.source j)
    (htgt : ∀ j, C'.target j = C.target (τ j)) (hsurj : Function.Surjective merge)
    (hmerge : ∀ i j, merge i = merge j ↔ EqvGen (fun a b => τ a = b) i j)
    (hA : AgreeOutside E E' U m') (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m')
    {r : E.State} {r' : E'.State} (hr : SameOuter E E' m' r r')
    {γ : Fin (E.resolution r).numEdges → Finset (Fin N)}
    {γ' : Fin (E'.resolution r').numEdges → Finset (Fin N)}
    (hγ : (E.resolution r).IsColouring γ) (hγ' : (E'.resolution r').IsColouring γ')
    (ho : SameOuterColours U γ γ') :
    ∃ c : Fin K ⊕ (Fin l ⊕ Fin l') → Fin N,
      (∀ i (q : {e // InDisc D U e}), (E.resolution r).tail i = D.tail q.1 →
        (E.resolution r).head i = D.head q.1 → γ i = {c (classBottom merge (C.name q))}) ∧
      ∀ i (q : {e // InDisc D' U e}), (E'.resolution r').tail i = D'.tail q.1 →
        (E'.resolution r').head i = D'.head q.1 → γ' i = {c (classTop merge (C'.name q))} := by
  have z := numCrossings_eq hs hm
  have z' := numCrossings_eq hs' hm'
  obtain ⟨g, hg⟩ := exists_chainColour C hA hs z hγ
  obtain ⟨g', hg'⟩ := exists_chainColour C' hA.symm hs' z' hγ'
  obtain ⟨hU, -, hne, hu, hu', hfit, hfit', -⟩ := id hA
  -- segments inside of the two resolutions
  have seg : ∀ {X : GlFoam.DrawnDiagram} {Y : GlFoam.DrawnDiagram} (s : Y.State),
      SameInside X Y U m m' → Y.IsUncoloured → FitsDisc Y U m' → Y.numCrossings = m' →
      ∀ q : {e // InDisc X U e}, ∃ i, (Y.resolution s).tail i = X.tail q.1 ∧
        (Y.resolution s).head i = X.head q.1 := fun s hXY hYu hY hYz q => by
    obtain ⟨a, ha, ht, hh⟩ := exists_inDisc_of_sameInside hXY q.2
    obtain ⟨i, it, ih, -⟩ := exists_inner_of_inDisc hU.convex hne hYu hY hYz s ha
    exact ⟨i, it.trans ht.symm, ih.trans hh.symm⟩
  have hsame : ∀ j, g' (.inl j) = g (.inl j) := fun j => by
    obtain ⟨hint, q, hq, hqs⟩ := C.source_rim j
    obtain ⟨-, q', hq', hqs'⟩ := C'.source_rim j
    obtain ⟨i, it, ih⟩ := seg r hs hu hfit z q
    obtain ⟨i', it', ih'⟩ := seg r' hs' hu' hfit' z' q'
    refine (Finset.singleton_injective ?_).symm
    rw [← hq, ← hg i q it ih, ← hq', ← hg' i' q' it' ih']
    exact colour_eq_at_rim hrim hA hs z z' hr hγ hγ' ho (i := i)
      ⟨it.symm ▸ q.2.1, ih.symm ▸ q.2.2⟩ hint (by rw [it, hqs]; exact left_mem_segment ℝ _ _)
      (by rw [it', hqs', hsrc]; exact left_mem_segment ℝ _ _)
  have hturn : ∀ j, g' (.inl j) = g (.inl (τ j)) := fun j => by
    obtain ⟨hint, q, hq, hqs⟩ := C.target_rim (τ j)
    obtain ⟨-, q', hq', hqs'⟩ := C'.target_rim j
    obtain ⟨i, it, ih⟩ := seg r hs hu hfit z q
    obtain ⟨i', it', ih'⟩ := seg r' hs' hu' hfit' z' q'
    refine (Finset.singleton_injective ?_).symm
    rw [← hq, ← hg i q it ih, ← hq', ← hg' i' q' it' ih']
    exact colour_eq_at_rim hrim hA hs z z' hr hγ hγ' ho (i := i)
      ⟨it.symm ▸ q.2.1, ih.symm ▸ q.2.2⟩ hint (by rw [ih, hqs]; exact right_mem_segment ℝ _ _)
      (by rw [ih', hqs', htgt]; exact right_mem_segment ℝ _ _)
  choose rep hrep using hsurj
  have key : ∀ {i j}, EqvGen (fun a b => τ a = b) i j → g (.inl i) = g (.inl j) := fun h => by
    induction h with
    | rel x y h => rw [← h, ← hsame x, hturn x]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  have hclass : ∀ j, g (.inl (rep (merge j))) = g (.inl j) := fun j =>
    key ((hmerge _ _).1 (hrep (merge j)))
  refine ⟨Sum.elim (fun a => g (.inl (rep a)))
    (Sum.elim (fun b => g (.inr b)) fun b => g' (.inr b)), fun i q ht hh => ?_, fun i q ht hh => ?_⟩
  · rw [hg i q ht hh]
    congr 1
    rcases C.name q with j | j
    exacts [(hclass j).symm, rfl]
  · rw [hg' i q ht hh]
    congr 1
    rcases C'.name q with j | j
    exacts [(hsame j).trans (hclass j).symm, rfl]

/-- **Insides of chains with a closure are rigid in the lowest degree.** -/
theorem isRigid_of_chainClosure {F F' : GlFoam.DrawnDiagram} (hN : 0 < N)
    (hm : D.numCrossings = m) (hm' : D'.numCrossings = m) (hrim : TouchesRimAtEnds D U)
    (hrim' : TouchesRimAtEnds D' U) (hsrc : ∀ j, C'.source j = C.source j)
    (htgt : ∀ j, C'.target j = C.target (τ j)) (hsurj : Function.Surjective merge)
    (hmerge : ∀ i j, merge i = merge j ↔ EqvGen (fun a b => τ a = b) i j)
    (hF : AgreeOutside F F' U 0) (hsF : SameInside D F U m 0) (hsF' : SameInside D' F' U m 0)
    (label : {e // ¬ InDisc F U e} → Fin k)
    (hnext : ∀ e e', F.head e.1 = F.tail e'.1 → label e = label e')
    (hjoin : ∀ e e', label e = label e' →
      EqvGen (fun x y : {e // ¬ InDisc F U e} => F.head x.1 = F.tail y.1) e e')
    (htail : ∀ e, F.tail e.1 ∈ U → F.tail e.1 = C.target (label e))
    (hhead : ∀ e, F.head e.1 ∈ U → F.head e.1 = C.source (label e)) {e : ℤ}
    (he : e = (K : ℤ) - k + l + l') : IsRigid N D D' U m ((1 - (N : ℤ)) * e) := by
  have w := numCrossings_eq hsF hm
  have w' := numCrossings_eq hsF' hm'
  obtain ⟨hU, -, hne, hu, hu', hfit, hfit', -⟩ := id hF
  have hτ : Function.Surjective τ := Finite.injective_iff_surjective.1 fun i j h =>
    C'.target_injective (by rw [htgt, htgt, h])
  have out : ∀ a : {e // ¬ InDisc F' U e}, ∃ b : {e // ¬ InDisc F U e},
      F.tail b.1 = F'.tail a.1 ∧ F.head b.1 = F'.head a.1 := fun a => by
    obtain ⟨b, hb, ht, hh⟩ := hF.symm.exists_not_inDisc a.2
    exact ⟨⟨b, hb⟩, ht.symm, hh.symm⟩
  choose tb htbt htbh using out
  obtain ⟨circle, hcw, hcin, hcout⟩ := exists_circle_of_closure w hu hfit hsF hrim C label hnext
    hjoin hhead (fun e he => ⟨label e, rfl, htail e he⟩) (σ := id) (π := id)
    Function.surjective_id (fun i j => ⟨fun h => by obtain rfl : i = j := h; exact .refl _,
      fun h => by induction h <;> simp_all⟩) (orientedState F)
  have hback : ∀ x, ∃ a, tb a = x := fun x => by
    obtain ⟨a, ha, ht, -⟩ := hF.exists_not_inDisc x.2
    exact ⟨⟨a, ha⟩, Subtype.ext (F.tail_injective ((htbt _).trans ht.symm))⟩
  choose back hback using hback
  have hjoin' : ∀ a b, label (tb a) = label (tb b) →
      EqvGen (fun x y : {e // ¬ InDisc F' U e} => F'.head x.1 = F'.tail y.1) a b := fun a b h => by
    have key : ∀ {x y}, EqvGen (fun x y : {e // ¬ InDisc F U e} => F.head x.1 = F.tail y.1) x y →
        EqvGen (fun x y : {e // ¬ InDisc F' U e} => F'.head x.1 = F'.tail y.1) (back x) (back y) :=
      fun h => by
        induction h with
        | rel x y h => exact .rel _ _ (by rw [← htbh, ← htbt, hback, hback, h])
        | refl x => exact .refl _
        | symm x y _ ih => exact .symm _ _ ih
        | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
    have hid : ∀ a, back (tb a) = a := fun a => Subtype.ext (F'.tail_injective (by
      rw [← htbt, hback, htbt]))
    simpa [hid] using key (hjoin _ _ h)
  obtain ⟨circle', hcw', hcin', hcout'⟩ := exists_circle_of_closure w' hu' hfit' hsF' hrim' C'
    (fun a => label (tb a)) (σ := τ) (π := merge)
    (fun a b h => hnext _ _ (by rw [htbh, htbt, h])) hjoin'
    (fun a ha => by rw [hsrc, ← htbh]; exact hhead _ (htbh a ▸ ha))
    (fun a ha => by
      obtain ⟨j, hj⟩ := hτ (label (tb a))
      exact ⟨j, hj, by rw [htgt, hj, ← htbt]; exact htail _ (htbt a ▸ ha)⟩)
    hsurj hmerge (orientedState F')
  let code : Fin K ⊕ (Fin l ⊕ Fin l') ≃ Fin (K + (l + l')) :=
    ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv
  let cls := fun i => code (classBottom merge (finSumFinEquiv.symm (circle i)))
  let cls' := fun i => code (Sum.map id Sum.inr (finSumFinEquiv.symm (circle' i)))
  have hcls : ∀ i q, (F.resolution (orientedState F)).tail i = D.tail q.1 →
      cls i = code (classBottom merge (C.name q)) := fun i q h => by
    simp only [cls, hcin i q h, Equiv.symm_apply_apply, Sum.map_id_id, id_eq]
  have hcls' : ∀ i q, (F'.resolution (orientedState F')).tail i = D'.tail q.1 →
      cls' i = code (classTop merge (C'.name q)) := fun i q h => by
    simp only [cls', hcin' i q h, Equiv.symm_apply_apply]
    rcases C'.name q with j | j <;> rfl
  -- each circle passes the inside
  have inner : ∀ {X G : GlFoam.DrawnDiagram} {n : ℕ} (s : G.State), SameInside X G U n 0 →
      G.IsUncoloured → FitsDisc G U 0 → G.numCrossings = 0 → ∀ q : {e // InDisc X U e},
        ∃ i, (G.resolution s).tail i = X.tail q.1 ∧ (G.resolution s).head i = X.head q.1 :=
    fun s hXG hGu hG hGz q => by
      obtain ⟨a, ha, ht, hh⟩ := exists_inDisc_of_sameInside hXG q.2
      obtain ⟨i, it, ih, -⟩ := exists_inner_of_inDisc hU.convex hne hGu hG hGz s ha
      exact ⟨i, it.trans ht.symm, ih.trans hh.symm⟩
  refine isRigid_of_closure (cls := cls) (cls' := cls') hN hm hm' hF hsF hsF' hcw hcw'
    (fun x => ?_) (fun δ δ' hδ hδ' ho => ?_)
    (fun E E' m' hA hs hs' r r' hr γ γ' hγ hγ' ho => ?_) (by subst he; push_cast; ring)
  · obtain ⟨x, rfl⟩ := code.surjective x
    rcases x with a | b | b
    · obtain ⟨j, rfl⟩ := hsurj a
      obtain ⟨i, hi⟩ := hcw.surjective (finSumFinEquiv (.inl j))
      exact ⟨.inl i, by simp only [Sum.elim_inl, cls, hi, Equiv.symm_apply_apply]; rfl⟩
    · obtain ⟨i, hi⟩ := hcw.surjective (finSumFinEquiv (.inr b))
      exact ⟨.inl i, by simp only [Sum.elim_inl, cls, hi, Equiv.symm_apply_apply]; rfl⟩
    · obtain ⟨i, hi⟩ := hcw'.surjective (finSumFinEquiv (.inr b))
      exact ⟨.inr i, by simp only [Sum.elim_inr, cls', hi, Equiv.symm_apply_apply]; rfl⟩
  · obtain ⟨c, hc, hc'⟩ := exists_classColour hm hm' hrim hsrc htgt hsurj hmerge hF hsF hsF'
      sameOuter_orientedState hδ hδ' ho
    obtain ⟨u, hu₁⟩ := hcw.isColouring_iff.1 hδ
    obtain ⟨u', hu₂⟩ := hcw'.isColouring_iff.1 hδ'
    refine ⟨fun x => c (code.symm x), funext fun i => ?_, funext fun i => ?_⟩
    · obtain ⟨y, hy⟩ := finSumFinEquiv.surjective (circle i)
      obtain ⟨q, hq⟩ := C.surjective y
      obtain ⟨i₀, it, ih⟩ := inner (orientedState F) hsF hu hfit w q
      have hi₀ : circle i₀ = circle i := by rw [hcin i₀ q it, hq, Sum.map_id_id, id_eq, hy]
      rw [show δ i = δ i₀ by simp only [hu₁, circleColouring, hi₀], hc i₀ q it ih,
        show cls i = cls i₀ by simp only [cls, hi₀], hcls i₀ q it]
      simp
    · obtain ⟨y, hy⟩ := finSumFinEquiv.surjective (circle' i)
      obtain ⟨q, hq⟩ : ∃ q, Sum.map merge id (C'.name q) = y :=
        ((Sum.map_surjective.2 ⟨hsurj, Function.surjective_id⟩).comp C'.surjective) y
      obtain ⟨i₀, it, ih⟩ := inner (orientedState F') hsF' hu' hfit' w' q
      have hi₀ : circle' i₀ = circle' i := by rw [hcin' i₀ q it, hq, hy]
      rw [show δ' i = δ' i₀ by simp only [hu₂, circleColouring, hi₀], hc' i₀ q it ih,
        show cls' i = cls' i₀ by simp only [cls', hi₀], hcls' i₀ q it]
      simp
  · obtain ⟨c, hc, hc'⟩ := exists_classColour hm hm' hrim hsrc htgt hsurj hmerge hA hs hs' hr
      hγ hγ' ho
    refine ⟨fun i => {c (code.symm (cls i))}, fun i => {c (code.symm (cls' i))},
      hcw.isColouring_iff.2 ⟨fun x => c (classBottom merge (finSumFinEquiv.symm x)),
        funext fun i => by simp only [cls, circleColouring, Equiv.symm_apply_apply]⟩,
      hcw'.isColouring_iff.2 ⟨fun x => c (Sum.map id Sum.inr (finSumFinEquiv.symm x)),
        funext fun i => by simp only [cls', circleColouring, Equiv.symm_apply_apply]⟩,
      fun i i' hi ht hh => ?_, fun i j h₁ h₂ q₁ q₂ => ?_, fun i j h₁ h₂ q₁ q₂ => ?_⟩
    · obtain ⟨a, hat, hah⟩ : ∃ a, (F.resolution (orientedState F)).tail i = F.tail a ∧
          (F.resolution (orientedState F)).head i = F.head a := by
        change ∃ a, F.pieceTail (F.pieceAt (orientedState F) i) = F.tail a ∧
          F.pieceHead (F.pieceAt (orientedState F) i) = F.head a
        rcases F.pieceAt (orientedState F) i with a | ⟨x, _⟩
        exacts [⟨a, rfl, rfl⟩, (Fin.cast w x).elim0]
      obtain ⟨a', ha', at', ah'⟩ := hF.exists_not_inDisc (e := a) fun hin =>
        hi.elim (fun q => q (hat ▸ hin.1)) fun q => q (hah ▸ hin.2)
      have h₁ := hcout i ⟨a, fun hin =>
        hi.elim (fun q => q (hat ▸ hin.1)) fun q => q (hah ▸ hin.2)⟩ hat
      have h₂ := hcout' i' ⟨a', ha'⟩ (ht.trans (hat.trans at'))
      rw [show tb ⟨a', ha'⟩ = ⟨a, _⟩ from
        Subtype.ext (F.tail_injective ((htbt _).trans at'.symm))] at h₂
      simp only [cls, cls', h₁, h₂, Equiv.symm_apply_apply, Sum.map_inl, id_eq]
      rfl
    · obtain ⟨a, ha, at', ah'⟩ :=
        exists_inDisc_of_inner hU.convex hne hfit w (orientedState F) h₁ h₂
      obtain ⟨q, hq, qt, qh⟩ := exists_inDisc_of_sameInside (sameInside_symm hsF) ha
      show ({c (code.symm (cls i))} : Finset (Fin N)) = γ j
      rw [hc j ⟨q, hq⟩ (q₁.trans (at'.symm.trans qt)) (q₂.trans (ah'.symm.trans qh)),
        hcls i ⟨q, hq⟩ (at'.symm.trans qt), Equiv.symm_apply_apply]
    · obtain ⟨a, ha, at', ah'⟩ :=
        exists_inDisc_of_inner hU.convex hne hfit' w' (orientedState F') h₁ h₂
      obtain ⟨q, hq, qt, qh⟩ := exists_inDisc_of_sameInside (sameInside_symm hsF') ha
      show ({c (code.symm (cls' i))} : Finset (Fin N)) = γ' j
      rw [hc' j ⟨q, hq⟩ (q₁.trans (at'.symm.trans qt)) (q₂.trans (ah'.symm.trans qh)),
        hcls' i ⟨q, hq⟩ (at'.symm.trans qt), Equiv.symm_apply_apply]

/-- **Insides of chains whose arcs are nested in a round disc are rigid in the lowest degree.** -/
theorem isRigid_of_innerChains {o : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hN : 0 < N)
    (hag : AgreeOutside D D' (Canon.roundDisc o ρ) m) (hm : D.numCrossings = m)
    (hm' : D'.numCrossings = m) (hrim : TouchesRimAtEnds D (Canon.roundDisc o ρ))
    (hrim' : TouchesRimAtEnds D' (Canon.roundDisc o ρ))
    {C : InnerChains (Canon.roundDisc o ρ) D k l} {C' : InnerChains (Canon.roundDisc o ρ) D' k l'}
    (hnest : C.IsNested o ρ) (hsrc : ∀ j, C'.source j = C.source j)
    (htgt : ∀ j, C'.target j = C.target (τ j)) (hsurj : Function.Surjective merge)
    (hmerge : ∀ i j, merge i = merge j ↔ EqvGen (fun a b => τ a = b) i j) {e : ℤ}
    (he : e = (K : ℤ) - k + l + l') :
    IsRigid N D D' (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * e) := by
  obtain ⟨F, F', label, hF, -, -, hsF, hsF', -, hnext, hjoin, htail, hhead⟩ :=
    exists_chainClosure hρ hag hm hm' hrim' C hnest
  exact isRigid_of_chainClosure hN hm hm' hrim hrim' hsrc htgt hsurj hmerge hF hsF hsF' label hnext
    hjoin htail hhead he

end FloerLinks.LocalMaps

end
