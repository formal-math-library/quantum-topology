/-
The formal value of a cobordism that is one saddle over a disc.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Values.FormalValues

/-!
# The value of a single column

A cobordism between drawn links that is, over the whole time, one elementary column with a saddle
over a disc has as formal value the map that a column puts together from a map over the disc and
the identity outside.  The map over the disc is primitive: up to homotopy only signs divide it.

## Main results

* `StatementNotions.exists_isFine_hasValue`: a fine surface close to a cobordism has its value;
* `StatementNotions.exists_primitive_value`: the value of a saddle column.
-/

noncomputable section

open Set

namespace StatementNotions

open CategoryTheory Canon Canon.LinkCobordism Canon.LinkHomology Canon.BarNatan

variable {X Y : DrawnDiagram}

/-- A fine surface has one value by columns, of whatever sort. -/
theorem value_unique {G : LinkCobordism X.link Y.link} (hG : G.IsFine) {P Q}
    {φ ψ : formalKhTheory.obj X ⟶ formalKhTheory.obj Y}
    (hφ : formalKhTheory.HasValueWithin G P 0 X 1 Y φ)
    (hψ : formalKhTheory.HasValueWithin G Q 0 X 1 Y ψ) : φ = ψ :=
  hφ.unique isLawful_formalKhTheory hG.hasSmallValues hG.columnsAbsorb hψ

/-- Arbitrarily close to a cobordism there is a fine surface with its formal value. -/
theorem exists_isFine_hasValue {T : LinkCobordism X.link Y.link}
    {φ : formalKhTheory.obj X ⟶ formalKhTheory.obj Y}
    (hφ : T.IsFormalValue X.drawing Y.drawing φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v G, IsSmallShift ε v ∧ T.IsShifted v G ∧ G.IsFine ∧
      formalKhTheory.HasValue G 0 X 1 Y φ := by
  obtain ⟨S, J, χ, hS, hχ, rfl⟩ := hφ
  obtain ⟨δ, hδ, hnear⟩ := ColumnTheory.IsMovieValue.exists_forall_hasValue
    isLawful_formalKhTheory (fun _ _ _ h => h.hasSmallValues) (fun _ _ _ h => h.columnsAbsorb)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hab hsub hL hL' hsw ⟨_, hψ, e⟩ =>
      e ▸ hsw.isStableValue hab hsub hL hL' hψ) hχ.isMovieValue
    (ColumnTheory.HasValueWithin.refl (X := X) S.slice_zero)
    (ColumnTheory.HasValueWithin.refl (X := Y) S.slice_one)
  obtain ⟨v, hv, hchain⟩ := exists_fine_chain (fun _ : Unit => hS.symm)
    (fun _ => IsSliceAt.isGenericOver_of_drawing S.slice_zero X.drawing)
    (fun _ => IsSliceAt.isGenericOver_of_drawing S.slice_one Y.drawing) (lt_min hε hδ)
  obtain ⟨A, G, hA, hG, hfine, hfine', hsteps⟩ := hchain ()
  refine ⟨v, G, hv.mono (min_le_left _ _), hG, hfine', ?_⟩
  have hval : formalKhTheory.HasValue A 0 X 1 Y ((toKobUpToSign ℤ).map χ) := by
    have h := hnear v A (hv.mono (min_le_right _ _)) hA hfine
    have e := (Category.id_comp (X := formalKhTheory.obj X) (Y := formalKhTheory.obj Y)
      ((toKobUpToSign ℤ).map χ ≫ 𝟙 _)).trans (Category.comp_id _)
    exact e ▸ h
  refine (ColumnTheory.hasValue_of_reflTransGen (Step := WindowStep) (fun _ h => h.hasSmallValues)
    (fun B C hB hC hBC _ _ hβ hγ => hBC.value_eq hB hC hB.hasSmallValues hB.columnsAbsorb
      hC.hasSmallValues hC.columnsAbsorb (hB.sharesApart hC) (hasMorseGenerators C) hβ hγ)
    hfine (Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _ hsteps) hval).2

/-- **The value of a saddle column.**  Up to a shift of the surface it comes from a primitive map
over the disc. -/
theorem exists_primitive_value {T : LinkCobordism X.link Y.link} {c : ℝ × ℝ} {r : ℝ}
    (hT : T.IsElementaryColumn c r 0 1 (-1)) :
    ∃ (G : LinkCobordism X.link Y.link) (K : G.ColumnCut c r 0 1 X.drawing Y.drawing)
      (f : K.discBracket ⟶ K.discBracket'),
      G.IsElementaryColumn c r 0 1 (-1) ∧ IsPrimitiveMap (-1 + K.signShift) f ∧
        T.IsFormalValue X.drawing Y.drawing (K.map f) := by
  obtain ⟨hM, hd⟩ := hT.kind.resolve_left fun h => by simp at h
  obtain ⟨ε, hε, hstable⟩ := hM.exists_stable_column hT.toIsColumn hd
  obtain ⟨φ, hφ⟩ := T.exists_isFormalValue X.drawing Y.drawing
  obtain ⟨v, G, hv, hG, hfine, hval⟩ := exists_isFine_hasValue hφ hε
  have hcol := hstable v hv G hG.carrier_eq
  obtain ⟨K⟩ := hcol.toIsColumn.exists_columnCut G.slice_zero G.slice_one X.drawing Y.drawing
  -- the value by columns so small that they are simple and inside the disc or off the picture
  obtain ⟨δ, hδ, hinner⟩ := hcol.toIsColumn.exists_small_inner hfine
  obtain ⟨δ', hδ', hsimple⟩ := hfine.exists_small_simple
  obtain ⟨ψ, hψ⟩ := hfine.hasSmallValues (min δ δ') 0 (lt_min hδ hδ') 0 1 X Y zero_le_one
    (fun _ => subset_rfl) G.slice_zero G.slice_one
  obtain rfl := value_unique hfine hval hψ
  obtain ⟨f, hf, hmap⟩ := K.exists_disc_map
    (P := fun c' r' s t => G.IsSmallColumn δ 0 c' r' s t ∧ G.IsSimpleColumn c' r' s t)
    hcol.toIsColumn G.slice_zero G.slice_one
    (fun S S' => ColumnCut.Section.IsKindMap (-1) S S')
    (fun _ _ _ _ _ hst htu hf hg => hf.comp
      (fun _ _ hp hq hpt hqt => hcol.critical_unique hp hpt hq hqt) hst htu hg)
    (fun _ _ _ _ hgen hf => ColumnCut.Section.isKindMap_renumber hgen hf)
    (fun S S' hP hel _ K' _ _ hρ _ cE cE' hsame hdir _ hf => ColumnCut.Section.isKindMap_step hfine
      (fun h hp hpt hpt' => h.degree_eq hcol hp hpt hpt') hP.2 hel K' hρ cE cE' hsame hdir hf)
    (fun hP hr has htb => hinner hP.1 hr has htb)
    (hψ.mono fun _ _ _ _ h => ⟨h.mono (min_le_left _ _) le_rfl,
      hsimple (h.mono (min_le_right _ _) le_rfl)⟩)
  obtain ⟨p, hp, hnd, -⟩ := (hcol.kind.resolve_left fun h => by simp at h).1.exists_critical
  exact ⟨G, K, f, hcol, hf.2 ⟨p, hnd.1, hp.2.2⟩, hmap ▸ hφ⟩

end StatementNotions
