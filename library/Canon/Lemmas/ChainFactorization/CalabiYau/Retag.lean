/-
Renaming of tags.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.PhaseMap

/-!
# Renaming tags

An injective renaming of tags that keeps their intervals does not change the values at the lists,
and carries two-phase maps to two-phase maps.
-/

universe w u v t t'

open scoped TensorProduct

namespace ChainFactorization.UnitalExtendedCalabiYau

variable {Λ : Type u} {ι : Type t} {ι' : Type t'} {K : Type w} [CommRing K] {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim} {lab : ι → Λ × Λ} {lab' : ι' → Λ × Λ}
  {j : ι → ι'} (hj : ∀ i, lab' (j i) = lab i)

include hj in
/-- Renaming keeps the intervals. -/
theorem map_lab_comp (U : List ι) : U.map (lab' ∘ j) = U.map lab :=
  List.map_congr_left fun i _ => hj i

/-- The values at a list of tags and at the renamed list are the same. -/
noncomputable def retag (S : List ι) : Φ.obj (S.map lab) →ₗ[K] Φ.obj ((S.map j).map lab') :=
  Φ.perm (IntervalPerm.ofEq (by simp [map_lab_comp hj]))

/-- Reordering commutes with renaming. -/
theorem retag_relabel (hinj : Function.Injective j) (S T : List ι) (x : Φ.obj (S.map lab)) :
    Φ.relabel lab' (S.map j) (T.map j) (retag hj S x) = retag hj T (Φ.relabel lab S T x) := by
  classical
  by_cases h : S.Perm T ∧ S.Nodup
  · obtain ⟨hp, hS⟩ := h
    have hS' : (S.map j).Nodup := hS.map hinj
    have hσ := IntervalPerm.keepsTags_ofPerm (lab := lab) hp hS
    have e : ∀ (U : List ι), (U.map j).map lab' = U.map lab := fun U => by simp [map_lab_comp hj]
    have hτ : (((IntervalPerm.ofEq (e S)).trans (IntervalPerm.ofPerm lab hp hS)).trans
        (IntervalPerm.ofEq (e T).symm)).KeepsTags lab' := by
      intro i
      have h := congrArg j (hσ (i.cast (by simp)))
      simpa [IntervalPerm.trans, IntervalPerm.ofEq, List.get_eq_getElem] using h
    rw [Φ.relabel_eq_perm (hp.map j) hS' hτ, Φ.relabel_eq_perm hp hS hσ]
    simp only [retag, Φ.perm_trans, Φ.perm_ofEq_trans, Φ.perm_ofEq_self]
  · rw [Φ.relabel_of_not h, Φ.relabel_of_not fun H =>
      h ⟨(List.map_perm_map_iff hinj).1 H.1, H.2.of_map j⟩]
    simp

include hj in
/-- A disc acting on renamed tags. -/
theorem slotAct_retag {g : Disc Λ} {I O : List ι} {hI : I.map lab = g.source}
    {hO : O.map lab = g.target} (S : List ι) (x : Φ.obj ((S ++ I).map lab)) :
    Φ.slotAct lab' g (show (I.map j).map lab' = g.source by simp [← hI, map_lab_comp hj])
        (show (O.map j).map lab' = g.target by simp [← hO, map_lab_comp hj]) (S.map j)
        (Φ.perm (IntervalPerm.ofEq (by simp [map_lab_comp hj])) x) =
      Φ.perm (IntervalPerm.ofEq (by simp [map_lab_comp hj])) (Φ.slotAct lab g hI hO S x) := by
  simp only [slotAct, LinearMap.comp_apply, Φ.perm_ofEq_trans]
  have h := Φ.act_ofEq (show S.map lab = (S.map j).map lab' by simp [map_lab_comp hj]) g
    (Φ.perm (IntervalPerm.ofEq (show (S ++ I).map lab = S.map lab ++ g.source by simp [hI])) x)
  rw [Φ.perm_ofEq_trans] at h
  rw [h, Φ.perm_ofEq_trans]

namespace Emitter

/-- `c'` is `c` with renamed tags. -/
structure Retags (c : Emitter Φ lab) (c' : Emitter Φ lab') : Prop where
  tags_eq : c'.tags = c.tags.map j
  deg_eq : c'.deg = c.deg
  app_eq : ∀ (S : List ι) (_ : (S ++ c.tags).Nodup) (x : Φ.obj (S.map lab)),
    c'.app (S.map j) (retag hj S x) =
      Φ.perm (IntervalPerm.ofEq (by simp [tags_eq, map_lab_comp hj])) (c.app S x)

/-- Renamed emitters emit renamed tags. -/
theorem emitted_retag {cs : List (Emitter Φ lab)} {cs' : List (Emitter Φ lab')}
    (h : List.Forall₂ (Retags hj) cs cs') : emitted cs' = (emitted cs).map j := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [ih, h.tags_eq]

/-- A list of renamed emitters is the renamed list. -/
theorem emit_retag (hinj : Function.Injective j) {cs : List (Emitter Φ lab)}
    {cs' : List (Emitter Φ lab')} (h : List.Forall₂ (Retags hj) cs cs') {S : List ι}
    (hN : (S ++ emitted cs).Nodup) (x : Φ.obj (S.map lab)) :
    emit cs' (S.map j) (retag hj S x) =
      Φ.perm (IntervalPerm.ofEq (by simp [emitted_retag hj h, map_lab_comp hj])) (emit cs S x) := by
  induction h with
  | nil =>
    show Φ.relabel lab' (S.map j) (S.map j ++ []) (retag hj S x) =
      Φ.perm _ (Φ.relabel lab S (S ++ []) x)
    have hS : S.Nodup := hN.of_append_left
    rw [Φ.relabel_eq_ofEq (List.append_nil _).symm (hS.map hinj),
      Φ.relabel_eq_ofEq (List.append_nil _).symm hS, retag, Φ.perm_ofEq_trans]
    exact (Φ.perm_ofEq_trans _ _ x).symm
  | @cons c c' cs cs' hc ht ih =>
    have hN' : ((S ++ emitted cs) ++ c.tags).Nodup := by simpa using hN
    have hN'' : ((S.map j ++ emitted cs') ++ c'.tags).Nodup := by
      simpa [emitted_retag hj ht, hc.tags_eq] using hN'.map hinj
    have e : (S ++ emitted cs).map j = S.map j ++ emitted cs' := by simp [emitted_retag hj ht]
    rw [emit_cons_apply, emit_cons_apply, ih hN'.of_append_left,
      Φ.relabel_eq_ofEq (by simp) hN', Φ.relabel_eq_ofEq (by simp) hN'', Φ.perm_ofEq_trans]
    have key := c'.app_relabel (S := (S ++ emitted cs).map j) (T := S.map j ++ emitted cs')
      (by rw [e])
      (by rw [e]; exact hN'') (retag hj (S ++ emitted cs) (emit cs S x))
    rw [hc.app_eq _ hN', Φ.relabel_eq_ofEq e (by rw [e]; exact hN''.of_append_left), retag,
      Φ.perm_ofEq_trans, Φ.relabel_eq_ofEq (congrArg (· ++ c'.tags) e) (by rw [e]; exact hN''),
      Φ.perm_ofEq_trans] at key
    rw [key, Φ.perm_ofEq_trans]

/-- A disc without inputs on renamed tags. -/
theorem retags_ofDisc (hinj : Function.Injective j) {g : Disc Λ} (hg : g.source = []) (B : List ι)
    (hB : B.map lab = g.target) :
    Retags hj (Emitter.ofDisc (Φ := Φ) g hg B hB)
      (Emitter.ofDisc g hg (B.map j) (by simp [← hB, map_lab_comp hj])) where
  tags_eq := rfl
  deg_eq := rfl
  app_eq S hN x := by
    have hS : S.Nodup := hN.of_append_left
    show Φ.slotAct lab' g (I := []) hg.symm
        (show (B.map j).map lab' = g.target by simp [← hB, map_lab_comp hj]) (S.map j)
        (Φ.relabel lab' (S.map j) (S.map j ++ []) (retag hj S x)) =
      Φ.perm _ (Φ.slotAct lab g (I := []) hg.symm hB S (Φ.relabel lab S (S ++ []) x))
    rw [Φ.relabel_eq_ofEq (List.append_nil _).symm (hS.map hinj),
      Φ.relabel_eq_ofEq (List.append_nil _).symm hS, retag, Φ.perm_ofEq_trans]
    have key := slotAct_retag hj (I := []) (hI := hg.symm) (hO := hB) S
      (Φ.perm (IntervalPerm.ofEq (show S.map lab = (S ++ []).map lab by simp)) x)
    rw [Φ.perm_ofEq_trans] at key
    exact key

end Emitter

namespace Absorber

/-- `f'` is `f` with renamed tags. -/
structure Retags (f : Absorber Φ lab) (f' : Absorber Φ lab') : Prop where
  tags_eq : f'.tags = f.tags.map j
  deg_eq : f'.deg = f.deg
  app_eq : ∀ (S : List ι) (_ : (S ++ f.tags).Nodup) (x : Φ.obj ((S ++ f.tags).map lab)),
    f'.app (S.map j) (Φ.perm (IntervalPerm.ofEq (by simp [tags_eq, map_lab_comp hj])) x) =
      retag hj S (f.app S x)

/-- Renamed absorbers absorb renamed tags. -/
theorem absorbed_retag {fs : List (Absorber Φ lab)} {fs' : List (Absorber Φ lab')}
    (h : List.Forall₂ (Retags hj) fs fs') : absorbed fs' = (absorbed fs).map j := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [ih, h.tags_eq]

/-- A list of renamed absorbers is the renamed list. -/
theorem absorb_retag (hinj : Function.Injective j) {fs : List (Absorber Φ lab)}
    {fs' : List (Absorber Φ lab')} (h : List.Forall₂ (Retags hj) fs fs') {S : List ι}
    (hN : (S ++ absorbed fs).Nodup) (x : Φ.obj ((S ++ absorbed fs).map lab)) :
    absorb fs' (S.map j)
        (Φ.perm (IntervalPerm.ofEq (by simp [absorbed_retag hj h, map_lab_comp hj])) x) =
      retag hj S (absorb fs S x) := by
  induction h generalizing S with
  | nil =>
    show Φ.relabel lab' (S.map j ++ []) (S.map j) _ = retag hj S (Φ.relabel lab (S ++ []) S x)
    have hS : S.Nodup := hN.of_append_left
    rw [Φ.relabel_eq_ofEq (List.append_nil _) (by simpa using hS.map hinj),
      Φ.relabel_eq_ofEq (List.append_nil _) (by simpa using hS), retag]
    exact (Φ.perm_ofEq_trans _ _ x).trans (Φ.perm_ofEq_trans _ _ x).symm
  | @cons f f' fs fs' hf ht ih =>
    have hN' : ((S ++ f.tags) ++ absorbed fs).Nodup := by simpa using hN
    have e : (S ++ f.tags).map j = S.map j ++ f'.tags := by simp [hf.tags_eq]
    have hM : ((S.map j ++ f'.tags) ++ absorbed fs').Nodup := by
      simpa [absorbed_retag hj ht, hf.tags_eq] using hN'.map hinj
    rw [absorb_cons_apply, absorb_cons_apply, Φ.relabel_eq_ofEq (by simp) hN,
      Φ.relabel_eq_ofEq (by simp) (by simpa using hM), Φ.perm_ofEq_trans]
    have key := absorb_relabel fs' (S := (S ++ f.tags).map j) (T := S.map j ++ f'.tags) (by rw [e])
      (by rw [e]; exact hM)
      (Φ.perm (IntervalPerm.ofEq (by simp [absorbed_retag hj ht, map_lab_comp hj]))
        (Φ.perm (IntervalPerm.ofEq (show (S ++ absorbed (f :: fs)).map lab =
          ((S ++ f.tags) ++ absorbed fs).map lab by simp)) x))
    rw [Φ.relabel_eq_ofEq e (by rw [e]; exact hM.of_append_left), ih hN',
      Φ.relabel_eq_ofEq (congrArg (· ++ absorbed fs') e) (by rw [e]; exact hM), retag] at key
    simp only [Φ.perm_ofEq_trans] at key
    rw [← hf.app_eq S hN'.of_append_left]
    exact congrArg _ key

end Absorber

open Emitter Absorber in
/-- A two-phase map with renamed tags is the renamed map. -/
theorem phaseMap_retag (hinj : Function.Injective j) {cs : List (Emitter Φ lab)}
    {cs' : List (Emitter Φ lab')} {fs : List (Absorber Φ lab)} {fs' : List (Absorber Φ lab')}
    (hc : List.Forall₂ (Emitter.Retags hj) cs cs') (hf : List.Forall₂ (Absorber.Retags hj) fs fs')
    {S T : List ι} (h : (S ++ emitted cs).Perm (T ++ absorbed fs))
    (hN : (S ++ emitted cs).Nodup) (x : Φ.obj (S.map lab)) :
    phaseMap cs' fs' (S.map j) (T.map j) (retag hj S x) =
      retag hj T (phaseMap cs fs S T x) := by
  have e : (S ++ emitted cs).map j = S.map j ++ emitted cs' := by simp [emitted_retag hj hc]
  have e' : (T ++ absorbed fs).map j = T.map j ++ absorbed fs' := by simp [absorbed_retag hj hf]
  have hM : ((T ++ absorbed fs).map j).Nodup := (h.nodup_iff.1 hN).map hinj
  rw [phaseMap_apply, phaseMap_apply, emit_retag hj hinj hc hN,
    ← absorb_retag hj hinj hf (h.nodup_iff.1 hN)]
  refine congrArg _ ?_
  have key := retag_relabel hj hinj (S ++ emitted cs) (T ++ absorbed fs) (emit cs S x)
  have key' := congrArg (Φ.perm (IntervalPerm.ofEq (congrArg (List.map lab') e'))) key
  rw [retag, retag, Φ.perm_ofEq_trans] at key'
  rw [← key', ← Φ.relabel_eq_ofEq e' hM, Φ.relabel_trans (h.map j)]
  conv_rhs =>
    rw [← Φ.relabel_trans (T := S.map j ++ emitted cs') (by simp [emitted_retag hj hc]),
      Φ.relabel_eq_ofEq e (hN.map hinj), Φ.perm_ofEq_trans]

end ChainFactorization.UnitalExtendedCalabiYau
