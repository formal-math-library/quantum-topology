/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.Inv.Subdivision
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Base
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.DecoratedFacets
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.EndsAgree
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.RenamedNet
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarStep

/-!
# The state sum is invariant under isomorphisms relative to the ends

The carried complexes with one value persist along starrings and renamings; at a common
subdivision of two isomorphic bordisms a complex carried by the one is carried by the other, so
each state sum of the one is a state sum of the other.

## Main results

* `DefectTQFT.IsCarriedNet.iff_of_carEquiv`;
* `DefectTQFT.stateSumMap_eq_of_isoRelEnds`.
-/

universe u

open Finset Pachner

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k]

/-- A complex with these simplices is determined up to the empty set. -/
theorem faces_eq_of_insert_empty {n c : ℕ} {L : Fin (n + 1) → Type u}
    {K K' : StratifiedComplex L c} (h : insert ∅ K'.faces = insert ∅ K.faces) :
    K'.faces = K.faces := by
  ext s
  have hs := Set.ext_iff.1 h s
  simp only [Set.mem_insert_iff] at hs
  exact ⟨fun h' => (hs.1 (.inr h')).resolve_left (nonempty_of_mem_faces h').ne_empty,
    fun h' => (hs.2 (.inr h')).resolve_left (nonempty_of_mem_faces h').ne_empty⟩

/-- The simplices of a renamed complex. -/
theorem insert_empty_faces_map {K : StratifiedComplex (trivialRTLabel k) 0} {f : ℕ → ℕ}
    (hf : Set.InjOn f K.vertices) :
    insert ∅ (K.map f).faces = rename f (insert ∅ K.faces) := by
  ext s
  constructor
  · rintro (rfl | hs)
    · exact ⟨∅, Set.mem_insert _ _, image_empty f⟩
    · obtain ⟨r, hr, rfl⟩ := exists_of_mem_faces_map hs
      exact ⟨r, Set.mem_insert_of_mem _ hr, rfl⟩
  · rintro ⟨r, rfl | hr, rfl⟩
    · exact Or.inl (image_empty f)
    · exact Or.inr ((mem_faces_map hf).2 ⟨r, hr, rfl⟩)

variable {W : StratifiedComplex (trivialRTLabel k) 0} {E : NetEnds k} {car : ℕ → Finset ℕ} {v : k}

/-- Along starrings and renamings that keep carriers a value is carried on both sides or on
neither. -/
theorem IsCarriedNet.iff_of_carEquiv (hE : ∀ s ∈ E.faces, ¬ W.IsTop s) {S S' : Set (Finset ℕ)}
    (h : CarEquiv ∅ car S S') :
    (∃ K, insert ∅ K.faces = S ∧ IsCarriedNet W E car v K) ↔
      ∃ K, insert ∅ K.faces = S' ∧ IsCarriedNet W E car v K := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel A A' h =>
    obtain ⟨hA, -, ⟨p, q, w, hpq, he, hw, -, hcw, rfl⟩ | ⟨π, -, hπ, rfl⟩⟩ := h
    · constructor
      · rintro ⟨K, rfl, hK⟩
        have hwK : w ∉ K.vertices := fun hwK => hw {w} (.inr hwK) (mem_singleton_self w)
        have heK : {p, q} ∈ K.faces := he.resolve_left (insert_ne_empty p {q})
        exact ⟨K.starEdge p q w, insert_faces_starEdge hwK,
          hK.starEdge hE hpq hwK heK hcw⟩
      · rintro ⟨K, hK, hnet⟩
        exact hnet.exists_of_starEdge hE hA hpq hw he hcw hK
    · constructor
      · rintro ⟨K, rfl, hK⟩
        exact ⟨K.map π, insert_empty_faces_map π.injective.injOn,
          hK.map π.injective.injOn fun x hx => hπ x (Set.mem_insert_of_mem _ hx)⟩
      · rintro ⟨K, hK, hnet⟩
        refine ⟨K.map π.symm, ?_, hnet.map π.symm.injective.injOn fun y hy => ?_⟩
        · rw [insert_empty_faces_map π.symm.injective.injOn, hK, rename_rename,
            Equiv.symm_comp_self, rename_id]
        · obtain ⟨t, ht, hty⟩ : ({y} : Finset ℕ) ∈ rename π A :=
            hK ▸ Set.mem_insert_of_mem _ hy
          obtain ⟨x, hx, rfl⟩ := mem_image.1
            ((show t.image π = {y} from hty).symm ▸ mem_singleton_self y)
          rw [Equiv.symm_apply_apply, hπ x (hA.subset_vertexSet ht hx)]

/-- A complex with the simplices of `W`, carried and oriented by it vertex by vertex, is `W`. -/
theorem eq_of_identity_carrier {K : StratifiedComplex (trivialRTLabel k) 0}
    (hc : W.IsCarried K fun x => {x}) (ho : W.IsOrientedBy K fun x => {x})
    (hfaces : K.faces = W.faces) : K = W := by
  classical
  have hlab : ∀ s, K.label s = W.label s := fun s => by
    by_cases hs : s ∈ K.faces
    · rw [hc.label_eq s hs, biUnion_singleton_eq_self]
    · have hs' : s ∉ W.faces := hfaces ▸ hs
      rw [mem_faces, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
        at hs hs'
      rw [hs, hs']
  refine ext_of_isTop hlab fun t ht => ?_
  have htW : W.IsTop t := by obtain ⟨x, hx, hxc⟩ := ht; exact ⟨x, hlab t ▸ hx, hxc⟩
  have htf : t ∈ K.faces := by obtain ⟨x, hx, -⟩ := ht; exact mem_faces.2 (by rw [hx]; rfl)
  have htn : 0 < t.card := card_pos.2 (nonempty_of_mem_faces htf)
  have : NeZero t.card := ⟨htn.ne'⟩
  let p : ℕ → ℕ → ℝ := fun x => Pi.single x 1
  have hp : LinearIndependent ℝ fun i => p (t.orderEmbOfFin rfl i) :=
    (Pi.linearIndependent_single_one ℕ ℝ).comp _ (t.orderEmbOfFin rfl).injective
  obtain ⟨a, ha, hasum, hgen, -⟩ :=
    exists_isGeneralPoint hp hp (K.finite_vertices.image p) (K.finite_vertices.image p)
  set y : ℕ → ℝ := ∑ i, a i • p (t.orderEmbOfFin rfl i) with hy
  have hyv : ∀ i, y (t.orderEmbOfFin rfl i) = a i := fun i => by
    rw [hy, Finset.sum_apply,
      sum_eq_single i (fun j _ hj => ?_) fun h => (h (mem_univ i)).elim]
    · simp [p]
    · simp [p, (t.orderEmbOfFin rfl).injective.ne hj.symm]
  have hy0 : ∀ v ∉ t, y v = 0 := fun v hv => by
    rw [hy, Finset.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    have : v ≠ t.orderEmbOfFin rfl i := fun h => hv (h ▸ orderEmbOfFin_mem t rfl i)
    simp [p, this]
  have hyin : ∀ v ∈ t, ∃ i, y v = a i := fun v hv => by
    obtain ⟨i, rfl⟩ : ∃ i, t.orderEmbOfFin rfl i = v :=
      Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hv)
    exact ⟨i, hyv i⟩
  have h := ho.sum_hitSign t htW p (fun x _ => ⟨by simp [p], fun v hv => by
      simp [p, (mem_singleton.not.1 hv)]⟩) y
    (fun v => ⟨fun hv => by_contra fun hvt => hv (hy0 v hvt), fun hv => by
      obtain ⟨i, hi⟩ := hyin v hv; rw [hi]; exact (ha i).ne'⟩)
    (fun v => (em (v ∈ t)).elim (fun hv => by
      obtain ⟨i, hi⟩ := hyin v hv; rw [hi]; exact (ha i).le) fun hv => (hy0 v hv).ge)
    (by
      conv_lhs => rw [← image_orderEmbOfFin_univ t rfl,
        sum_image fun i _ j _ hij => (t.orderEmbOfFin rfl).injective hij]
      simp only [hyv, hasum]) hgen
  have hfilter : K.finite_faces.toFinset.filter (fun s => s.biUnion (fun x => {x}) = t) = {t} := by
    ext s
    simp only [mem_filter, Set.Finite.mem_toFinset, biUnion_singleton_eq_self, mem_singleton]
    exact ⟨And.right, fun hst => ⟨hst ▸ htf, hst⟩⟩
  have hdet : frameDet t rfl (fun i => p (t.orderEmbOfFin rfl i)) = 1 := by
    rw [frameDet, ← Matrix.det_one (n := Fin t.card) (R := ℝ)]
    congr 1
    ext i j
    simp [p, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hfilter, sum_singleton, dif_pos rfl, hitSign_of_exists ⟨a, ha, hy.symm⟩, hdet, sign_one,
    SignType.coe_one, mul_one, Units.val_inj] at h
  exact h

variable {M N : DefectObj (trivialRTData k)} {μ : ObjectMarking M.complex}
  {ν : ObjectMarking N.complex}

/-- The ends of a decorated bordism hold no top simplex. -/
theorem not_isTop_of_mem_bordismEnds {W : Prebordism M N} (hW : W.IsDecorated)
    (a : ObjectColouring M.complex) (b : ObjectColouring N.complex) {s : Finset ℕ}
    (hs : s ∈ (bordismEnds W μ ν a b).faces) : ¬ W.complex.IsTop s := fun ⟨x, hx, hc⟩ => by
  have := hW.hasFacets.card_le s ((mem_bordismEnds_faces hW.hasFacets).1 hs) x hx
  omega

/-- Each state sum of a bordism is one of every bordism isomorphic to it relative to the ends. -/
theorem exists_decoration_stateSum_eq {W W' : Prebordism M N} (hW : W.IsDecorated)
    (hW' : W'.IsDecorated) (h : W.IsoRelEnds W')
    (d : Decoration W.complex W.inMap W.outMap μ ν)
    (d' : Decoration W'.complex W'.inMap W'.outMap μ ν)
    (a : ObjectColouring M.complex) (b : ObjectColouring N.complex) :
    ∃ d'' : Decoration W'.complex W'.inMap W'.outMap μ ν,
      d''.1.stateSum W'.inMap W'.outMap a b = d.1.stateSum W.inMap W.outMap a b := by
  classical
  obtain ⟨e, hin, hout⟩ := h
  have hfac := hW.hasFacets
  have hfac' := hW'.hasFacets
  set E := bordismEnds W μ ν a b
  set E' := bordismEnds W' μ ν a b
  obtain ⟨A, car, car', ι, ι', q, r, hι, hι', hA, hA', hpt, hlin⟩ := exists_commonSubdivision e
  have start : ∀ {X : Prebordism M N} (hX : X.IsDecorated)
      (dX : Decoration X.complex X.inMap X.outMap μ ν) {π : Equiv.Perm ℕ} {c : ℕ → Finset ℕ},
      (∀ x ∈ X.complex.vertices, c (π x) = {x}) →
      CarEquiv ∅ c (rename π (insert ∅ X.complex.faces)) A →
      ∃ K, insert ∅ K.faces = A ∧ IsCarriedNet X.complex (bordismEnds X μ ν a b) c
        (dX.1.stateSum X.inMap X.outMap a b) K := fun {X} hX dX {π c} hπ hlink =>
    (IsCarriedNet.iff_of_carEquiv (fun _ => not_isTop_of_mem_bordismEnds hX a b) hlink).1
      ⟨X.complex.map π, insert_empty_faces_map π.injective.injOn,
        (isCarriedNet_self hX hX.hasFacets dX).map π.injective.injOn hπ⟩
  obtain ⟨K, hKA, hK⟩ := start hW d hι hA
  obtain ⟨K', hK'A, hK'⟩ := start hW' d' hι' hA'
  have hplaced : e.IsPlaced K car car' q r :=
    ⟨fun x hx => hpt x (hKA ▸ Set.mem_insert_of_mem _ hx),
      fun s hs => hlin s (hKA ▸ Set.mem_insert_of_mem _ hs)⟩
  have hfaces : K'.faces = K.faces := faces_eq_of_insert_empty (hK'A.trans hKA.symm)
  have hends := fun g' => exists_pullback_agree (μ := μ) (ν := ν) (a := a) (b := b)
    hW hW' hfac hfac' hplaced hin hout hK.isCarried g'
  have heq : K' = K := by
    refine hplaced.eq_of_isOrientedBy (E := ↑(E.pullback K car id).faces) hK.isCarried
      hK.isOrientedBy hK.hasFacets hK'.isCarried hK'.isOrientedBy ?_ hfaces
      fun s hs => not_isTop_of_mem_bordismEnds hW a b (mem_filter.1 hs).2
    have h1 := hK'.hasFacets
    have h2 : (E'.pullback K' car' id).faces = (E.pullback K car id).faces := by
      rw [← (hends id).1]
      simp only [NetEnds.pullback]
      rw [show faceFinset K' = faceFinset K from
        ext fun s => by rw [mem_faceFinset, mem_faceFinset, hfaces]]
    rwa [h2] at h1
  subst heq
  have hnet : IsCarriedNet W'.complex E' car' (d.1.stateSum W.inMap W.outMap a b) K' := by
    refine ⟨hK'.isCarried, hK'.isOrientedBy, hK'.hasFacets, hK'.exists_segments, ?_⟩
    obtain ⟨c, hc, hval⟩ := hK.exists_value
    refine ⟨c, hc.congr (hends id).1 fun f v hv hvE => ((hends id).2.1 f v hv hvE).2,
      fun anc hanc g' hg' => ?_⟩
    obtain ⟨hg1, hg2, hg3⟩ := hends g'
    obtain ⟨g, hg, hlet⟩ := hg3 hg'
    rw [← hval anc hanc g hg]
    exact GraphChoices.netValue_congr _ hg1 (fun τ s hs _ => hlet τ s hs)
      fun f v hv hvE => (hg2 f v hv hvE).1
  obtain ⟨B, hB, hBnet⟩ := (IsCarriedNet.iff_of_carEquiv
    (fun _ => not_isTop_of_mem_bordismEnds hW' a b) hA').2 ⟨K', hK'A, hnet⟩
  have hBW := hBnet.map (f := ι'.symm) (car' := fun x => {x}) ι'.symm.injective.injOn
    fun y hy => by
      obtain ⟨t, ht, hty⟩ : ({y} : Finset ℕ) ∈ rename ι' (insert ∅ W'.complex.faces) :=
        hB ▸ Set.mem_insert_of_mem _ hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1
        ((show t.image ι' = {y} from hty).symm ▸ mem_singleton_self y)
      rcases ht with rfl | ht
      · exact absurd hx (notMem_empty x)
      · rw [Equiv.symm_apply_apply, hι' x (mem_vertices_of_mem ht hx)]
  have hBeq : B.map ι'.symm = W'.complex := by
    have hBfaces : (B.map ι'.symm).faces = W'.complex.faces := faces_eq_of_insert_empty (by
      rw [insert_empty_faces_map ι'.symm.injective.injOn, hB, rename_rename,
        Equiv.symm_comp_self, rename_id]
      rfl)
    exact eq_of_identity_carrier hBW.isCarried hBW.isOrientedBy hBfaces
  rw [hBeq] at hBW
  exact hBW.exists_decoration hW' hfac'

/-- **The state sum is invariant under isomorphisms relative to the ends.** -/
theorem stateSumMap_eq_of_isoRelEnds {W W' : Prebordism M N} (hW : W.IsDecorated)
    (hW' : W'.IsDecorated) (h : W.IsoRelEnds W')
    (d : Decoration W.complex W.inMap W.outMap μ ν)
    (d' : Decoration W'.complex W'.inMap W'.outMap μ ν) : d.stateSumMap = d'.stateSumMap := by
  refine LinearMap.ext fun g => funext fun y => finsum_congr fun x => ?_
  obtain ⟨d'', hd⟩ := exists_decoration_stateSum_eq hW hW' h d d' x y
  rw [← hd, Decoration.stateSum_eq hW' d'' d']

end DefectTQFT
