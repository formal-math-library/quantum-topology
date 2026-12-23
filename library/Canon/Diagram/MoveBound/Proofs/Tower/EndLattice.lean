/-
The loops of an end of a cusped manifold make up the lattice of its cusp.
-/
import Canon.Manifold3.GromovNorm.Proofs.Ends.CuspEnd

/-!
# The lattice of an end

A loop in the cross-section of a product end, put at some height and lifted from a point over the
base point, ends at the translate of that point by an element of the group of the structure.  These
elements make up a conjugate of the lattice of the cusp of the end: the loops high in the end lift
into one horoball, and a segment in the horoball projects into the end.

## Main results

* `LowDimensionalTopology.Tower.LiftsTo.square`: the element is unchanged in a square of loops.
* `LowDimensionalTopology.Tower.exists_lattice_of_end`
-/

noncomputable section

open Set Matrix Topology Hyperbolic Hyperbolic.CompleteStructure Manifold3.GromovThurston
open scoped unitInterval

namespace LowDimensionalTopology.Tower

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The lift of the loop `ℓ` from `q` ends at the translate of `q` by `g`. -/
def LiftsTo {x : X} (ℓ : Path x x) (q : UpperHalfSpace)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : Prop :=
  ∃ G : Path q (g q), ∀ s, S.proj (G s) = ℓ s

variable {S} {x y : X} {ℓ : Path x x} {q : UpperHalfSpace}

/-- Every loop lifts from every point over its base point. -/
theorem exists_liftsTo (ℓ : Path x x) (hq : S.proj q = x) : ∃ g ∈ S.Γ, LiftsTo S ℓ q g := by
  let G := S.proj_isCoveringMap.liftPath ℓ.toContinuousMap q (ℓ.source.trans hq.symm)
  have hG : ∀ s, S.proj (G s) = ℓ s := fun s =>
    congrFun (S.proj_isCoveringMap.liftPath_lifts _ _ _) s
  obtain ⟨g, hg, hgq⟩ := S.proj_eq_iff_exists_mem.1
    (hq.trans (ℓ.target.symm.trans (hG 1).symm))
  exact ⟨g, hg, ⟨G, S.proj_isCoveringMap.liftPath_zero _ _ _, hgq.symm⟩, hG⟩

/-- A path over a path is the lift from its first point. -/
theorem lift_unique {c : C(I, X)} {G G' : C(I, UpperHalfSpace)} (hG : ∀ s, S.proj (G s) = c s)
    (hG' : ∀ s, S.proj (G' s) = c s) (h0 : G 0 = G' 0) : G = G' := by
  have hs : c 0 = S.proj (G 0) := (hG 0).symm
  rw [(S.proj_isCoveringMap.eq_liftPath_iff' hs).2 ⟨funext hG, rfl⟩,
    (S.proj_isCoveringMap.eq_liftPath_iff' hs).2 ⟨funext hG', h0.symm⟩]

/-- The element of a loop is unique. -/
theorem LiftsTo.eq {g g' : UpperHalfSpace ≃ᵢ UpperHalfSpace} (h : LiftsTo S ℓ q g)
    (h' : LiftsTo S ℓ q g') (hg : g ∈ S.Γ) (hg' : g' ∈ S.Γ) : g = g' := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨G', hG'⟩ := h'
  have hq : g q = g' q := by
    rw [← G.target, ← G'.target]
    exact DFunLike.congr_fun (lift_unique (c := ℓ.toContinuousMap) (G := G.toContinuousMap)
      (G' := G'.toContinuousMap) hG hG' (G.source.trans G'.source.symm)) 1
  have h1 := S.free (g'⁻¹ * g) (S.Γ.mul_mem (S.Γ.inv_mem hg') hg) q (by
    show g'.symm (g q) = q
    rw [hq, IsometryEquiv.symm_apply_apply])
  rwa [inv_mul_eq_one, eq_comm] at h1

/-- **A square of loops.**  If loops are the rows of a square with equal columns at both sides,
then the first and the last have the same element from the ends of a lift of the column. -/
theorem LiftsTo.square {y : X} {ℓ' : Path y y} {q' : UpperHalfSpace}
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (h : LiftsTo S ℓ q g) (hg : g ∈ S.Γ)
    (F : C(I × I, X)) (hcol : ∀ u, F (u, 0) = F (u, 1)) (h0 : ∀ s, F (0, s) = ℓ s)
    (h1 : ∀ s, F (1, s) = ℓ' s) (V : Path q q') (hV : ∀ u, S.proj (V u) = F (u, 0)) :
    LiftsTo S ℓ' q' g := by
  obtain ⟨G₀, hG₀⟩ := h
  have hH0 : ∀ s, F (0, s) = S.proj (G₀.toContinuousMap s) := fun s => (h0 s).trans (hG₀ s).symm
  let G := S.proj_isCoveringMap.liftHomotopy F G₀.toContinuousMap hH0
  have hG : ∀ u s, S.proj (G (u, s)) = F (u, s) := fun u s =>
    congrFun (S.proj_isCoveringMap.liftHomotopy_lifts F G₀.toContinuousMap hH0) (u, s)
  have hG0 : ∀ s, G (0, s) = G₀ s :=
    fun s => S.proj_isCoveringMap.liftHomotopy_zero F G₀.toContinuousMap hH0 s
  have hleft : ∀ u, G (u, 0) = V u := fun u => DFunLike.congr_fun (lift_unique
    (c := F.comp ⟨fun u => (u, 0), by fun_prop⟩) (G := G.comp ⟨fun u => (u, 0), by fun_prop⟩)
    (G' := V.toContinuousMap) (fun u => hG u 0) hV ((hG0 0).trans (G₀.source.trans V.source.symm)))
    u
  have hright : ∀ u, G (u, 1) = g (V u) := fun u => DFunLike.congr_fun (lift_unique
    (c := F.comp ⟨fun u => (u, 1), by fun_prop⟩) (G := G.comp ⟨fun u => (u, 1), by fun_prop⟩)
    (G' := (⟨g, g.continuous⟩ : C(UpperHalfSpace, UpperHalfSpace)).comp V.toContinuousMap)
    (fun u => hG u 1)
    (fun u => (S.proj_apply_of_mem hg _).trans ((hV u).trans (hcol u)))
    ((hG0 1).trans (G₀.target.trans (congrArg g V.source.symm)))) u
  exact ⟨⟨G.comp ⟨fun s => (1, s), by fun_prop⟩, (hleft 1).trans V.target,
    (hright 1).trans (congrArg g V.target)⟩, fun s => (hG 1 s).trans (h1 s)⟩

/-- The constant loop gives the identity. -/
theorem liftsTo_refl (hq : S.proj q = x) : LiftsTo S (Path.refl x) q 1 :=
  ⟨Path.refl q, fun _ => hq⟩

/-- The reversed loop gives the inverse. -/
theorem LiftsTo.symm {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (h : LiftsTo S ℓ q g) (hg : g ∈ S.Γ) :
    LiftsTo S ℓ.symm q g⁻¹ := by
  obtain ⟨G, hG⟩ := h
  refine ⟨(G.symm.map g.symm.continuous).cast (g.symm_apply_apply q).symm rfl, fun s => ?_⟩
  show S.proj (g.symm (G.symm s)) = ℓ.symm s
  exact (S.proj_apply_of_mem (S.Γ.inv_mem hg) _).trans (hG _)

/-- The product of loops gives the product. -/
theorem LiftsTo.trans {ℓ' : Path x x} {g g' : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : LiftsTo S ℓ q g) (h' : LiftsTo S ℓ' q g') (hg : g ∈ S.Γ) :
    LiftsTo S (ℓ.trans ℓ') q (g * g') := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨G', hG'⟩ := h'
  refine ⟨(G.trans (G'.map g.continuous)).cast rfl rfl, fun s => ?_⟩
  show S.proj (G.trans (G'.map g.continuous) s) = _
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hG _
  · exact (S.proj_apply_of_mem hg _).trans (hG' _)

/-- Homotopic loops have the same element. -/
theorem LiftsTo.congr {ℓ' : Path x x} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : LiftsTo S ℓ q g) (hg : g ∈ S.Γ) (hl' : ℓ.Homotopic ℓ') : LiftsTo S ℓ' q g := by
  obtain ⟨H⟩ := hl'
  have hq : S.proj q = x := by
    obtain ⟨G, hG⟩ := h
    simpa using hG 0
  refine h.square hg H.toContinuousMap (fun u => ?_) H.apply_zero H.apply_one (Path.refl q)
    fun u => hq.trans (H.source u).symm
  exact (H.source u).trans (H.target u).symm

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ}
  {A : Type*} [TopologicalSpace A] {e : A × ℝ → X}

/-- The loop of the cross-section at a height. -/
def loopAt (hec : Continuous e) {a₀ : A} (ℓ : Path a₀ a₀) (t : ℝ) :
    Path (e (a₀, t)) (e (a₀, t)) :=
  ℓ.map (hec.comp (continuous_id.prodMk continuous_const))

/-- The element of a loop does not depend on the height. -/
theorem LiftsTo.of_height (hec : Continuous e) {a₀ : A} {ℓ : Path a₀ a₀} {t t' : ℝ}
    {q' : UpperHalfSpace} {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : LiftsTo S (loopAt hec ℓ t) q γ) (hγ : γ ∈ S.Γ) (V : Path q q')
    (hV : ∀ u : I, S.proj (V u) = e (a₀, (1 - (u : ℝ)) * t + u * t')) :
    LiftsTo S (loopAt hec ℓ t') q' γ :=
  h.square hγ ⟨fun p => e (ℓ p.2, (1 - (p.1 : ℝ)) * t + p.1 * t'), by fun_prop⟩ (fun u => by simp)
    (fun s => by simp [loopAt]) (fun s => by simp [loopAt]) V fun u => by simpa using hV u

/-- A lift inside the translates of a horoball stays in one of them. -/
theorem apply_eq_of_forall_mem_deepCusp (h : S.IsCuspCoordinates m l g a b) (i : Fin k)
    {δ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hδ : δ ∈ S.Γ) {T : ℝ} (hT : 1 ≤ T)
    {G : I → UpperHalfSpace} (hG : Continuous G) (hG0 : G 0 ∈ δ '' ((g i • ·) '' {p | T < p.t}))
    (hGT : ∀ s, S.proj (G s) ∈ S.deepCusp (g i) T) :
    G 1 ∈ δ '' ((g i • ·) '' {p | T < p.t}) := by
  set B : Set UpperHalfSpace := (g i • ·) '' {p | T < p.t}
  have hB : IsOpen B :=
    (moebius (g i)).toHomeomorph.isOpenMap _
      (isOpen_lt continuous_const (continuous_snd.comp UpperHalfSpace.continuous_coords))
  have himg : ∀ ε : UpperHalfSpace ≃ᵢ UpperHalfSpace, IsOpen (ε '' B) := fun ε =>
    ε.toHomeomorph.isOpenMap _ hB
  set W : Set UpperHalfSpace :=
    ⋃ ε ∈ {ε | ε ∈ S.Γ ∧ Disjoint (δ '' B) (ε '' B)}, ε '' B
  have hsub : range G ⊆ δ '' B ∪ W := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨p, hp, hps⟩ := hGT s
    obtain ⟨ε, hε, hεp⟩ := S.proj_eq_iff_exists_mem.1 hps
    by_cases hd : Disjoint (δ '' B) (ε '' B)
    · exact Or.inr (mem_biUnion (⟨hε, hd⟩ : ε ∈ S.Γ ∧ _) (hεp ▸ mem_image_of_mem ε hp))
    left
    obtain ⟨_, ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩, _, ⟨p₂, hp₂, rfl⟩, heq⟩ := not_disjoint_iff.1 hd
    obtain ⟨-, hcl⟩ := h.eq_of_apply_eq (i := i) (j := i) (γ := δ⁻¹ * ε)
      (S.Γ.mul_mem (S.Γ.inv_mem hδ) hε) (hT.trans_lt hp₂) (hT.trans_lt hp₁) (by
        show δ.symm (ε (g i • p₂)) = g i • p₁
        rw [show ε (g i • p₂) = δ (g i • p₁) from heq, IsometryEquiv.symm_apply_apply])
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    obtain ⟨u, v, huv⟩ :=
      exists_int_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hcl
    refine ⟨g i • UpperHalfSpace.shift (u * a i + v * b i) p₀,
      ⟨UpperHalfSpace.shift (u * a i + v * b i) p₀, hp₀, rfl⟩, ?_⟩
    rw [← huv, ← hεp]
    exact δ.apply_symm_apply _
  refine (isPreconnected_range hG).subset_left_of_subset_union (himg δ)
    (isOpen_biUnion fun ε _ => himg ε) ?_ hsub ⟨_, mem_range_self 0, hG0⟩ (mem_range_self 1)
  exact disjoint_iUnion₂_right.2 fun ε hε => hε.2

/-- **The lattice of an end.**  The elements of the loops of the cross-section make up a conjugate
of the lattice of the cusp with which the end is cofinal. -/
theorem exists_lattice_of_end [CompactSpace A] [ConnectedSpace A]
    (h : S.IsCuspCoordinates m l g a b) (he : IsOpenEmbedding e)
    (hcl : ∀ t : ℝ, IsClosed (e '' {p | t ≤ p.2})) (a₀ : A) (t : ℝ)
    (hq : S.proj q = e (a₀, t)) :
    ∃ i, ∃ δ ∈ S.Γ, (∀ T, 1 ≤ T → ∃ t', e '' {p | t' < p.2} ⊆ S.deepCusp (g i) T) ∧
      (∀ t', ∃ T, 1 ≤ T ∧ S.deepCusp (g i) T ⊆ e '' {p | t' < p.2}) ∧
      (∀ ℓ : Path a₀ a₀, ∀ γ ∈ S.Γ, LiftsTo S (loopAt he.continuous ℓ t) q γ →
        δ⁻¹ * γ * δ ∈ Subgroup.closure {(m i).1, (l i).1}) ∧
      ∀ γ, δ⁻¹ * γ * δ ∈ Subgroup.closure {(m i).1, (l i).1} →
        ∃ ℓ : Path a₀ a₀, LiftsTo S (loopAt he.continuous ℓ t) q γ := by
  obtain ⟨i, hin, hout⟩ := exists_cusp_of_end h he hcl
  obtain ⟨t₁, h₁⟩ := hin 1 le_rfl
  obtain ⟨T, hT, hT₁⟩ := hout t₁
  obtain ⟨t₃, h₃⟩ := hin T hT
  set t₄ := t₃ + 1
  have ht₄ : t₃ < t₄ := lt_add_one t₃
  -- go up along the end
  let vert : C(I, X) := ⟨fun u => e (a₀, (1 - (u : ℝ)) * t + u * t₄), by
    exact he.continuous.comp (by fun_prop)⟩
  have hv0 : vert 0 = S.proj q := by simp [vert, hq]
  let V₀ := S.proj_isCoveringMap.liftPath vert q hv0
  have hV : ∀ u, S.proj (V₀ u) = vert u := fun u =>
    congrFun (S.proj_isCoveringMap.liftPath_lifts vert q hv0) u
  let V : Path q (V₀ 1) := ⟨V₀, S.proj_isCoveringMap.liftPath_zero vert q hv0, rfl⟩
  have hq' : S.proj (V₀ 1) = e (a₀, t₄) := (hV 1).trans (by simp [vert])
  obtain ⟨_, ⟨p, hp, rfl⟩, hpq⟩ := h₃ (mem_image_of_mem e (show (a₀, t₄).2 > t₃ from ht₄))
  obtain ⟨δ, hδ, hδp⟩ := S.proj_eq_iff_exists_mem.1 (hpq.trans hq'.symm)
  have hd : 1 < p.t := hT.trans_lt hp
  refine ⟨i, δ, hδ, hin, hout, fun ℓ γ hγ hl' => ?_, fun γ hγ => ?_⟩
  · obtain ⟨G, hG⟩ := hl'.of_height he.continuous hγ V hV
    obtain ⟨_, ⟨p', hp', rfl⟩, hp'q⟩ := apply_eq_of_forall_mem_deepCusp h i hδ hT G.continuous
      (by rw [G.source]; exact ⟨_, ⟨p, hp, rfl⟩, hδp⟩)
      fun s => by
        rw [hG s]
        exact h₃ (mem_image_of_mem e ht₄)
    refine (h.eq_of_apply_eq (i := i) (j := i) (γ := δ⁻¹ * γ * δ)
      (S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.inv_mem hδ) hγ) hδ) hd (hT.trans_lt hp') ?_).2
    show δ.symm (γ (δ (g i • p))) = g i • p'
    rw [hδp, ← G.target, ← hp'q, IsometryEquiv.symm_apply_apply]
  -- a segment in the horoball projects into the end
  have hγmem : γ ∈ S.Γ := by
    have hle : Subgroup.closure {(m i).1, (l i).1} ≤ S.Γ := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl) <;> exact Subtype.coe_prop _
    simpa [mul_assoc] using S.Γ.mul_mem (S.Γ.mul_mem hδ (hle hγ)) (S.Γ.inv_mem hδ)
  obtain ⟨u, v, huv⟩ :=
    exists_int_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hγ
  set w : ℂ := u * a i + v * b i
  have hend : γ (V₀ 1) = δ (g i • UpperHalfSpace.shift w p) := by
    rw [← huv p]
    show γ (V₀ 1) = δ (δ.symm (γ (δ (g i • p))))
    rw [IsometryEquiv.apply_symm_apply, hδp]
  let seg : C(I, UpperHalfSpace) :=
    ⟨fun s => δ (g i • UpperHalfSpace.shift ((s : ℝ) * w) p), δ.continuous.comp
      ((moebius (g i)).continuous.comp (Continuous.subtype_mk (by fun_prop) _))⟩
  let G : Path (V₀ 1) (γ (V₀ 1)) := ⟨seg, by
    show δ (g i • UpperHalfSpace.shift ((0 : I) * w) p) = _
    rw [show UpperHalfSpace.shift (((0 : I) : ℝ) * w) p = p from
      UpperHalfSpace.ext (by simp [UpperHalfSpace.shift]) rfl, hδp], by
    show δ (g i • UpperHalfSpace.shift ((1 : I) * w) p) = _
    rw [hend, show ((((1 : I) : ℝ) : ℂ) * w) = w by simp]⟩
  have hmem : ∀ s, S.proj (G s) ∈ range e := fun s => image_subset_range _ _ (hT₁
    ⟨g i • UpperHalfSpace.shift ((s : ℝ) * w) p,
      ⟨UpperHalfSpace.shift ((s : ℝ) * w) p, hp, rfl⟩,
      (S.proj_apply_of_mem hδ _).symm⟩)
  let back : C(I, A × ℝ) := ⟨fun s => he.isEmbedding.toHomeomorph.symm ⟨_, hmem s⟩,
    he.isEmbedding.toHomeomorph.symm.continuous.comp
      ((S.proj_continuous.comp G.continuous).subtype_mk _)⟩
  have hback : ∀ s, e (back s) = S.proj (G s) := fun s =>
    congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hmem s⟩)
  have hb0 : back 0 = (a₀, t₄) := he.injective ((hback 0).trans (by rw [G.source, hq']))
  have hb1 : back 1 = (a₀, t₄) := he.injective ((hback 1).trans
    (by rw [G.target, S.proj_apply_of_mem hγmem, hq']))
  let ℓ : Path a₀ a₀ := ⟨⟨fun s => (back s).1, continuous_fst.comp back.continuous⟩,
    congrArg Prod.fst hb0, congrArg Prod.fst hb1⟩
  let ρ : Path (e (a₀, t₄)) (e (a₀, t₄)) :=
    ⟨⟨fun s => e (back s), he.continuous.comp back.continuous⟩, congrArg e hb0, congrArg e hb1⟩
  refine ⟨ℓ, ?_⟩
  have hρ : LiftsTo S ρ (V₀ 1) γ := ⟨G, fun s => (hback s).symm⟩
  have hflat : LiftsTo S (loopAt he.continuous ℓ t₄) (V₀ 1) γ := by
    refine hρ.square hγmem
      ⟨fun z => e ((back z.2).1, (1 - (z.1 : ℝ)) * (back z.2).2 + z.1 * t₄),
        he.continuous.comp (by fun_prop)⟩
      (fun u => by simp [hb0, hb1]) (fun s => by simp [ρ]) (fun s => by simp [loopAt, ℓ])
      (Path.refl _) fun u => ?_
    simp only [hb0, ContinuousMap.coe_mk, Path.refl_apply, hq']
    ring_nf
  refine hflat.of_height he.continuous hγmem V.symm fun u => ?_
  show S.proj (V₀ (unitInterval.symm u)) = _
  rw [hV]
  show e (a₀, (1 - (unitInterval.symm u : ℝ)) * t + (unitInterval.symm u : ℝ) * t₄) = _
  rw [unitInterval.coe_symm_eq]
  ring_nf

end LowDimensionalTopology.Tower

end
