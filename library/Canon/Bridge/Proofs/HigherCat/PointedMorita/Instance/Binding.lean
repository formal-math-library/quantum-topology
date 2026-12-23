import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.ObjectData

/-!
# Moving binding squares along paths

A pair of binding squares of a vertical arrow with identity sides at the far corners, pasting to
a degenerate square, gives along a path of its companion edge a pair of binding squares of the
moved arrow, pasting to the degenerate square of it.

## Main results

* `HigherCat.PointedMorita.PathClass.exists_binding`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.PathClass

open SquareData

variable {C : SquareCalculus.{u}} (P : PathClass C)

/-- The binding squares of an arrow `v : x → z`, moved along a path of the edge. -/
theorem exists_binding {x z x' z' : C.Ob 0} {E : C.Ob 1} {v e p o : C.Mor 0}
    {f f' k : C.Mor 1} (fs : C.src f = E) (ft : C.tgt f = C.deg 1 z)
    (f₀ : C.resM (vtx ![0]) f = v) (f₁ : C.resM (vtx ![1]) f = C.one z)
    (fs' : C.src f' = C.deg 1 x) (ft' : C.tgt f' = E)
    (f₀' : C.resM (vtx ![0]) f' = C.one x) (f₁' : C.resM (vtx ![1]) f' = v)
    (paste : ∀ h, C.comp f' f h = C.degM 1 v) (hp : P.IsPath p)
    (ps : C.src p = x) (pt : C.tgt p = x') (os : C.src o = z) (ot : C.tgt o = z')
    (vs : C.src v = x) (vt : C.tgt v = z) (es : C.src e = x')
    (link : ∀ h h', C.comp p e h = C.comp v o h')
    (hk : P.IsPath k) (ks : C.src k = E) (k₀ : C.resM (vtx ![0]) k = p)
    (k₁ : C.resM (vtx ![1]) k = o) :
    ∃ b b' : C.Mor 1, C.src b = C.tgt k ∧ C.tgt b = C.deg 1 z' ∧
      C.resM (vtx ![0]) b = e ∧ C.resM (vtx ![1]) b = C.one z' ∧
      C.src b' = C.deg 1 x' ∧ C.tgt b' = C.tgt k ∧
      C.resM (vtx ![0]) b' = C.one x' ∧ C.resM (vtx ![1]) b' = e ∧
      ∀ h, C.comp b' b h = C.degM 1 e := by
  obtain ⟨k', kk, k't, -, ek, ek'⟩ := P.exists_symm hk
  obtain ⟨p', pp, p't, -, ep, ep'⟩ := P.exists_symm hp
  rw [pt] at pp ep'
  rw [ps] at p't ep
  have hfo : C.tgt f = C.src (C.degM 1 o) := by rw [ft, C.src_degM, os]
  have hkf : C.tgt k' = C.src (C.comp f _ hfo) := by rw [k't, ks, C.src_comp, fs]
  have hpf : C.tgt (C.degM 1 p') = C.src f' := by rw [C.tgt_degM, p't, fs']
  have hfk : C.tgt (C.comp _ f' hpf) = C.src k := by rw [C.tgt_comp, ft', ks]
  have hv : C.tgt v = C.src o := vt.trans os.symm
  have hpv : C.tgt p' = C.src (C.comp v o hv) := by rw [p't, C.src_comp, vs]
  have key : C.comp p' (C.comp v o hv) hpv = e := by
    have hpe : C.tgt p = C.src e := pt.trans es.symm
    rw [C.comp_congr rfl (link hpe hv).symm, ← C.assoc p' p e (p't.trans ps.symm) hpe,
      C.comp_congr ep' rfl, C.one_comp']
  refine ⟨C.comp k' _ hkf, C.comp _ k hfk, by rw [C.src_comp, kk],
    by rw [C.tgt_comp, C.tgt_comp, C.tgt_degM, ot], ?_, ?_,
    by rw [C.src_comp, C.src_comp, C.src_degM, pp], by rw [C.tgt_comp], ?_, ?_, fun h => ?_⟩
  · obtain ⟨a₁, a⟩ := resM_comp_eq (vtx ![0]) hfo f₀ ((C.resM_degM _ o).trans (C.degM_zero o))
    have hk' : C.resM (vtx ![0]) k' = p' := by
      obtain ⟨b₁, b⟩ := resM_comp_eq (vtx ![0]) kk k₀ rfl
      rw [ek, C.resM_one, ks] at b
      calc C.resM (vtx ![0]) k' = C.comp (C.comp p' p (p't.trans ps.symm)) _
            ((C.tgt_comp _ _ _).trans b₁) := by
            rw [C.comp_congr ep' rfl, C.one_comp']
        _ = C.comp p' (C.comp p _ b₁) ((p't.trans ps.symm).trans (C.src_comp _ _ _).symm) :=
            C.assoc _ _ _ _ _
        _ = p' := by rw [C.comp_congr rfl b.symm, C.comp_one']
    obtain ⟨c₁, c⟩ := resM_comp_eq (vtx ![0]) hkf hk' a
    rw [c]
    exact key
  · obtain ⟨a₁, a⟩ := resM_comp_eq (vtx ![1]) hfo f₁ ((C.resM_degM _ o).trans (C.degM_zero o))
    rw [C.one_comp'] at a
    obtain ⟨c₁, c⟩ := resM_comp_eq (vtx ![1]) hkf rfl a
    have e' := congrArg (C.resM (vtx ![1])) ek'
    obtain ⟨d₁, d⟩ := resM_comp_eq (vtx ![1]) k't rfl k₁
    rw [d, C.resM_one, ← C.tgt_resM, k₁, ot] at e'
    rw [c]
    exact e'
  · obtain ⟨a₁, a⟩ := resM_comp_eq (vtx ![0]) hpf ((C.resM_degM _ p').trans (C.degM_zero p')) f₀'
    rw [C.comp_one'] at a
    obtain ⟨c₁, c⟩ := resM_comp_eq (vtx ![0]) hfk a k₀
    rw [c]
    exact ep'
  · obtain ⟨a₁, a⟩ := resM_comp_eq (vtx ![1]) hpf ((C.resM_degM _ p').trans (C.degM_zero p')) f₁'
    obtain ⟨c₁, c⟩ := resM_comp_eq (vtx ![1]) hfk a k₁
    rw [c, C.assoc _ _ _ a₁ hv]
    exact key
  · have hff : C.tgt f' = C.src f := ft'.trans fs.symm
    have hvo : C.tgt (C.degM 1 v) = C.src (C.degM 1 o) := by rw [C.tgt_degM, C.src_degM, hv]
    rw [C.assoc _ k _ hfk (kk.trans (C.src_comp _ _ _).symm),
      C.comp_congr rfl (((C.assoc k k' _ kk hkf).symm).trans
        ((C.comp_congr ek rfl _).trans (C.one_comp' _))),
      C.assoc _ f' _ hpf (hff.trans (C.src_comp _ _ _).symm),
      C.comp_congr rfl (((C.assoc f' f _ hff hfo).symm).trans
        ((C.comp_congr (paste hff) rfl _).trans (C.resM_comp _ _ _ hv).symm))]
    exact (C.resM_comp _ _ _ hpv).symm.trans (congrArg _ key)

end HigherCat.PointedMorita.PathClass
