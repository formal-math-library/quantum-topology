/-
Tests of octahedral splittings.
-/
import Canon.KnotResurgence.OctahedralSplitting
import Canon.Lemmas.KnotResurgence.OctahedralExample
import Canon.ThreeDIndex.CuspTriangulation
import Mathlib.Data.Complex.Basic

/-!
# Tests: octahedral splittings

* One block cut into eight tetrahedra with all shapes `(1 + i) / 2`, the diagonal having parameter
  `1 - 1/z`, is a splitting; with `-i`, or with the vertices filled in, it is not.
* A splitting has `8 g` tetrahedra, shapes in the upper half plane and one parameter `i` in each
  tetrahedron.
* Its cusps correspond to the components of the link, so that the example splits no link of one
  block with another number of components.
-/

noncomputable section

namespace FundamentalShadowLink.OctahedralSanity

open TuraevViro OneBlock

/-- The strands of a tetrahedron of the example. -/
theorem image_strands : ∀ t : Bool × Fin 4,
    Finset.univ.image (strands t) = {0, 3, equator 0 t.2, equator 0 (t.2 + 1)} := by
  decide +kernel

/-- Across a side through the diagonal the example stays in the octahedron. -/
theorem gluing_interior : ∀ (t : Bool × Fin 4) (a : Fin 4), strands t a ≠ 0 → strands t a ≠ 3 →
    (pairing.symm (t, a) |> fun x => (pairing (x.1, !x.2)).1.1) = t.1 ∧
      ∀ b : Fin 4, b ≠ a →
        strands (pairing ((pairing.symm (t, a)).1, !(pairing.symm (t, a)).2)).1
          (Equiv.swap 1 2 b) = strands t b := by
  decide +kernel

/-- Across a truncation triangle the example goes on as the link says. -/
theorem gluing_truncation : ∀ (t : Bool × Fin 4) (a : Fin 4), strands t a = 0 ∨ strands t a = 3 →
    ∀ i : Fin 4, (Finset.univ.erase a).image (strands t) = strandsAt i →
      (pairing ((pairing.symm (t, a)).1, !(pairing.symm (t, a)).2)).1.1 =
          link₁.layerAcross (0, i) t.1 ∧
      ∀ b : Fin 4, b ≠ a → ∀ c : Fin 4, c ≠ i → strands t b = strandBetween i c →
        strands (pairing ((pairing.symm (t, a)).1, !(pairing.symm (t, a)).2)).1
            (Equiv.swap 1 2 b) =
          strandBetween (link₁.partner (0, i)).2 (link₁.gluing (0, i) c) := by
  decide +kernel

/-- Across a hexagon the example goes to the other layer. -/
theorem gluing_hexagon : ∀ (t : Bool × Fin 4) (a : Fin 4), strands t a = 0 ∨ strands t a = 3 →
    (∀ i : Fin 4, (Finset.univ.erase a).image (strands t) ≠ strandsAt i) →
      (pairing ((pairing.symm (t, a)).1, !(pairing.symm (t, a)).2)).1.1 = !t.1 ∧
      ∀ b : Fin 4, b ≠ a →
        strands (pairing ((pairing.symm (t, a)).1, !(pairing.symm (t, a)).2)).1
          (Equiv.swap 1 2 b) = strands t b := by
  decide +kernel

/-- In the example every gluing exchanges the vertices `1` and `2`. -/
theorem gluingPerm_eq (t : Bool × Fin 4) (a : Fin 4) :
    triangulation.gluingPerm t a = Equiv.swap 1 2 := by
  simp only [GluedTetrahedra.gluingPerm]
  split_ifs <;> simp

/-- Example: one block cut into eight tetrahedra around the strands `0`, `3`, all shapes
`(1 + i) / 2`. -/
theorem example_oneBlock :
    link₁.IsOctahedralSplitting triangulation fun _ => (1 + Complex.I) / 2 := by
  refine ⟨isOrientedIdeal, ⟨fun t => ((0, t.1), t.2), fun x => (x.1.2, x.2), fun t => rfl, ?_⟩,
    fun _ => 0, strands, fun t => ⟨?_, image_strands t, fun a b hab ha hb => ?_, fun a => ?_⟩⟩
  · rintro ⟨⟨v, l⟩, k⟩
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl
  · revert t
    decide +kernel
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 3 := by
      revert t a b
      decide +kernel
    rw [show ∀ h, TetEdge.parameterIndex ⟨({0, 3} : Finset (Fin 4)), h⟩ = 2 from fun _ => rfl]
    rfl
  · rw [gluingPerm_eq]
    refine ⟨fun h h' => ?_, fun h => ⟨fun i hi => ?_, fun hi => ?_⟩⟩
    · exact ⟨Prod.ext (Subsingleton.elim _ _) (gluing_interior t a h h').1,
        (gluing_interior t a h h').2⟩
    · exact ⟨Prod.ext (Subsingleton.elim _ _) (gluing_truncation t a h i hi).1,
        (gluing_truncation t a h i hi).2⟩
    · exact ⟨Prod.ext (Subsingleton.elim _ _) (gluing_hexagon t a h hi).1,
        (gluing_hexagon t a h hi).2⟩

/-- Value: the example is an oriented ideal triangulation. -/
theorem example_isOrientedIdeal : triangulation.IsOrientedIdeal :=
  isOrientedIdeal

/-- Property: there are four tetrahedra in each of the `2 g` octahedra. -/
theorem card_tet {g : ℕ} {D : FundamentalShadowLink g} {M : Type*} [TopologicalSpace M]
    {T : GluedTetrahedra M} {z : T.Tet → ℂ} (h : D.IsOctahedralSplitting T z) :
    Fintype.card T.Tet = 8 * g := by
  obtain ⟨-, octa, -⟩ := h
  rw [Fintype.card_congr octa]
  simp
  ring

/-- Property: every shape has positive imaginary part. -/
theorem im_pos {g : ℕ} {D : FundamentalShadowLink g} {M : Type*} [TopologicalSpace M]
    {T : GluedTetrahedra M} {z : T.Tet → ℂ} (h : D.IsOctahedralSplitting T z) (t : T.Tet) :
    0 < (z t).im := by
  obtain ⟨-, octa, d, vert, h⟩ := h
  obtain ⟨hinj, himg, hz, -⟩ := h t
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (himg.symm ▸ Finset.mem_insert_self _ _)
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1
    (himg.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hab : a ≠ b := fun e => by
    have := ha.symm.trans (e ▸ hb)
    revert this
    generalize d (octa t).1 = p
    revert p
    decide
  rw [hz a b hab ha hb]
  generalize TetEdge.parameterIndex _ = j
  fin_cases j <;> simp [rightAngleShape]

/-- Non-example: shapes `-i`, the negatively oriented octahedra. -/
theorem not_neg_I : ¬link₁.IsOctahedralSplitting triangulation fun _ => -Complex.I :=
  fun h => absurd (im_pos h (false, 0)) (by simp)

/-- The gluing of the example with no vertex cut off: a closed pseudo-manifold. -/
abbrev filled :
    GluedTetrahedra (GluedSpace pairing (fun _ => Equiv.swap 1 2) fun _ _ => False) where
  Tet := Bool × Fin 4
  Face := Fin 16
  side := pairing
  perm _ := Equiv.swap 1 2
  perm_apex := by decide
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- Non-example: the same eight tetrahedra with their vertices filled in are not ideal. -/
theorem not_filled : ¬link₁.IsOctahedralSplitting filled fun _ => (1 + Complex.I) / 2 :=
  fun h => h.1.1 (false, 0) 0

/-- Property: in each tetrahedron one parameter is `i`, the right angle at the diagonal. -/
theorem exists_parameter_eq_I {g : ℕ} {D : FundamentalShadowLink g} {M : Type*} [TopologicalSpace M]
    {T : GluedTetrahedra M} {z : T.Tet → ℂ} (h : D.IsOctahedralSplitting T z) (t : T.Tet) :
    ∃ j, UpperHalfSpace.edgeParameters (z t) j = Complex.I := by
  obtain ⟨-, octa, d, vert, h⟩ := h
  obtain ⟨hinj, himg, hz, -⟩ := h t
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (himg.symm ▸ Finset.mem_insert_self _ _)
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1
    (himg.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hab : a ≠ b := fun e => by
    have := ha.symm.trans (e ▸ hb)
    revert this
    generalize d (octa t).1 = p
    revert p
    decide
  refine ⟨TetEdge.parameterIndex ⟨{a, b}, Finset.card_pair hab⟩, ?_⟩
  rw [hz a b hab ha hb]
  generalize TetEdge.parameterIndex _ = j
  fin_cases j <;>
    simp [rightAngleShape, UpperHalfSpace.edgeParameters, Complex.ext_iff, Complex.div_re,
      Complex.div_im, Complex.normSq] <;> norm_num

/-- A vertex and its image across a face give the same cusp. -/
theorem mk_neighbour {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (t : T.Tet)
    {a b : Fin 4} (hb : b ≠ a) :
    Quot.mk T.VertexStep ((T.neighbourSide t a).1, T.gluingPerm t a b) = Quot.mk _ (t, b) := by
  obtain ⟨⟨f, i⟩, hf⟩ := T.side.surjective (t, a)
  have hn : T.neighbourSide t a = T.side (f, !i) := by simp [GluedTetrahedra.neighbourSide, ← hf]
  have hp : T.gluingPerm t a = if i then (T.perm f).symm else T.perm f := by
    simp [GluedTetrahedra.gluingPerm, ← hf]
  rw [hn, hp]
  cases i
  · exact (Quot.sound ⟨f, by rw [hf], by rw [hf]; exact hb, rfl⟩).symm
  · refine Quot.sound ⟨f, rfl, fun e => hb ?_, ?_⟩
    · have := T.perm_apex f
      rw [← (show (T.perm f).symm b = _ from e), hf] at this
      simpa using this
    · simp [hf]

/-- A face is not glued to itself. -/
theorem exists_gluingPerm_ne {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (t : T.Tet)
    (a : Fin 4) (h : (T.neighbourSide t a).1 = t) : ∃ b ≠ a, T.gluingPerm t a b ≠ b := by
  by_contra! hc
  obtain ⟨⟨f, i⟩, hf⟩ := T.side.surjective (t, a)
  have hn : T.neighbourSide t a = T.side (f, !i) := by simp [GluedTetrahedra.neighbourSide, ← hf]
  have hp : T.gluingPerm t a = if i then (T.perm f).symm else T.perm f := by
    simp [GluedTetrahedra.gluingPerm, ← hf]
  have ha : T.gluingPerm t a a = (T.neighbourSide t a).2 := by
    rw [hn, hp]
    have := T.perm_apex f
    cases i
    · simpa [hf] using this
    · rw [hf] at this
      simpa using ((T.perm f).eq_symm_apply.2 this).symm
  have hfix : T.gluingPerm t a a = a := by
    by_contra hne
    exact hne ((T.gluingPerm t a).injective (hc _ hne))
  have : T.side (f, !i) = T.side (f, i) := by
    rw [← hn, hf]
    exact Prod.ext h (ha.symm.trans hfix)
  simpa using T.side.injective this

/-- The vertices of the `k`-th tetrahedron of an octahedron. -/
def corners (p : Fin 3) (k : Fin 4) : Finset (Fin 6) :=
  {Fin.castLE (by decide) p, Fin.castLE (by decide) p + 3, equator (Fin.castLE (by decide) p) k,
    equator (Fin.castLE (by decide) p) (k + 1)}

/-- Property: the cusps of a splitting correspond to the components of the link, that is to the
classes of strands. -/
theorem nonempty_cusp_equiv_region {g : ℕ} {D : FundamentalShadowLink g} {M : Type*}
    [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}
    (h : D.IsOctahedralSplitting T z) : Nonempty (T.Cusp ≃ D.Region) := by
  obtain ⟨-, octa, d, vert, h⟩ := h
  have hinj t : Function.Injective (vert t) := (h t).1
  have himg t : Finset.univ.image (vert t) = corners (d (octa t).1) (octa t).2 := (h t).2.1
  have hvert t s (hs : s ∈ corners (d (octa t).1) (octa t).2) : ∃ b, vert t b = s := by
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 ((himg t).symm ▸ hs)
    exact ⟨b, hb⟩
  have hmem t b : vert t b ∈ corners (d (octa t).1) (octa t).2 :=
    himg t ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b)
  -- two neighbours in an octahedron
  have h1 : ∀ x k t t' b b', octa t = (x, k) → octa t' = (x, k + 1) → vert t b = vert t' b' →
      Quot.mk T.VertexStep (t, b) = Quot.mk _ (t', b') := by
    intro x k t t' b b' ht ht' hb
    obtain ⟨a, ha⟩ := hvert t (equator (Fin.castLE (by decide) (d x)) k) (by
      rw [ht]; simp [corners])
    have hne : ∀ (p : Fin 3) (k : Fin 4),
        equator (Fin.castLE (by decide) p) k ≠ Fin.castLE (by decide) p ∧
        equator (Fin.castLE (by decide) p) k ≠ Fin.castLE (by decide) p + 3 ∧
        equator (Fin.castLE (by decide) p) k ∉ corners p (k + 1) := by decide
    obtain ⟨hn, hl⟩ := ((h t).2.2.2 a).1 (by rw [ha, ht]; exact (hne _ _).1)
      (by rw [ha, ht]; exact (hne _ _).2.1)
    have hba : b ≠ a := by
      rintro rfl
      exact (hne (d x) k).2.2 (by simpa [← ha, hb, ht'] using hmem t' b')
    have hn' : (T.neighbourSide t a).1 = t' := by
      obtain ⟨c, hc⟩ := hvert t (equator (Fin.castLE (by decide) (d x)) (k + 1)) (by
        rw [ht]; simp [corners])
      have hne' : ∀ (p : Fin 3) (k k' : Fin 4),
          equator (Fin.castLE (by decide) p) (k + 1) ≠ equator (Fin.castLE (by decide) p) k ∧
          (equator (Fin.castLE (by decide) p) (k + 1) ∈ corners p k' → k' = k ∨ k' = k + 1) := by
        decide
      have hca : c ≠ a := by
        rintro rfl
        exact (hne' (d x) k 0).1 (hc.symm.trans ha)
      have hk := hmem (T.neighbourSide t a).1 (T.gluingPerm t a c)
      rw [hl c hca, hc, hn, ht] at hk
      rcases (hne' _ _ _).2 hk with hk | hk
      · have : (T.neighbourSide t a).1 = t :=
          octa.injective (Prod.ext hn (hk.trans (by rw [ht])))
        obtain ⟨b₀, hb₀, hb₁⟩ := exists_gluingPerm_ne T t a this
        exact (hb₁ (hinj t (by rw [← hl b₀ hb₀, this]))).elim
      · exact octa.injective (Prod.ext (hn.trans (by rw [ht, ht'])) (hk.trans (by rw [ht'])))
    rw [← mk_neighbour T t hba]
    have : T.gluingPerm t a b = b' := hinj t' (by rw [← hn', hl b hba, hb, hn'])
    rw [this, hn']
  -- one octahedron
  have h2 : ∀ t t' b b', (octa t).1 = (octa t').1 → vert t b = vert t' b' →
      Quot.mk T.VertexStep (t, b) = Quot.mk _ (t', b') := by
    intro t t' b b' ht hb
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, (octa t').2 = (octa t).2 + j := ⟨_, (add_sub_cancel _ _).symm⟩
    have hx : octa t' = ((octa t).1, (octa t).2 + j) := Prod.ext ht.symm hj
    have hc : vert t b ∈ corners (d (octa t).1) ((octa t).2 + j) := by
      rw [hb, ht, ← hj]; exact hmem t' b'
    fin_cases j
    · obtain rfl : t = t' := octa.injective (by rw [hx]; simp)
      rw [hinj t hb]
    · exact h1 _ _ _ _ _ _ rfl hx hb
    · have hc' : vert t b ∈ corners (d (octa t).1) ((octa t).2 + 1) := by
        have := hmem t b
        revert this hc
        generalize vert t b = s
        generalize d (octa t).1 = p
        generalize (octa t).2 = k
        revert s p k
        decide
      set u := octa.symm ((octa t).1, (octa t).2 + 1) with hu
      have hu' : octa u = ((octa t).1, (octa t).2 + 1) := by simp [hu]
      obtain ⟨c, hc⟩ := hvert u (vert t b) (by rw [hu']; exact hc')
      exact (h1 _ _ _ _ _ _ rfl hu' hc.symm).trans
        (h1 _ _ _ _ _ _ hu' (by rw [hx]; congr 1; simp [add_assoc]) (hc.trans hb))
    · exact (h1 _ _ _ _ _ _ hx (by rw [add_assoc]; simp) hb.symm).symm
  have hface t a : (Finset.univ.erase a).image (vert t) =
      (corners (d (octa t).1) (octa t).2).erase (vert t a) := by
    rw [Finset.image_erase (hinj t), himg]
  -- the two layers of a block
  have h3 : ∀ v s, ∃ t b t' b', octa t = ((v, false), (octa t).2) ∧
      octa t' = ((v, true), (octa t').2) ∧ vert t b = s ∧ vert t' b' = s ∧
      Quot.mk T.VertexStep (t, b) = Quot.mk _ (t', b') := by
    intro v s
    obtain ⟨k, x, hx, hs, hi⟩ : ∃ k x, (x = Fin.castLE (by decide) (d (v, false)) ∨
        x = Fin.castLE (by decide) (d (v, false)) + 3) ∧
        s ∈ (corners (d (v, false)) k).erase x ∧
        ∀ i, (corners (d (v, false)) k).erase x ≠ strandsAt i := by
      generalize d (v, false) = p
      revert p s
      decide
    set t := octa.symm ((v, false), k) with ht
    have ht' : octa t = ((v, false), k) := by simp [ht]
    obtain ⟨a, ha⟩ := hvert t x (by rcases hx with rfl | rfl <;> simp [ht', corners])
    obtain ⟨b, hb⟩ := hvert t s (by rw [ht']; exact Finset.mem_of_mem_erase hs)
    have hba : b ≠ a := by
      rintro rfl
      exact Finset.ne_of_mem_erase hs (hb.symm.trans ha)
    obtain ⟨hn, hl⟩ := (((h t).2.2.2 a).2 (by rw [ha, ht']; exact hx)).2
      (by rw [hface, ht', ha]; exact hi)
    refine ⟨t, b, (T.neighbourSide t a).1, T.gluingPerm t a b, by rw [ht'], ?_, hb,
      (hl b hba).trans hb, (mk_neighbour T t hba).symm⟩
    exact Prod.ext (hn.trans (by rw [ht']; rfl)) rfl
  -- the strands of a block
  have h4 : ∀ t b t' b', (octa t).1.1 = (octa t').1.1 → vert t b = vert t' b' →
      Quot.mk T.VertexStep (t, b) = Quot.mk _ (t', b') := by
    intro t b t' b' ht hb
    obtain ⟨u, c, u', c', hu, hu', hc, hc', huc⟩ := h3 (octa t).1.1 (vert t b)
    have h5 : ∀ t' b', (octa t').1.1 = (octa t).1.1 → vert t' b' = vert t b →
        Quot.mk T.VertexStep (t', b') = Quot.mk _ (u, c) := by
      intro t' b' ht' hb'
      rcases hl : (octa t').1.2 with _ | _
      · exact h2 _ _ _ _ (by rw [hu]; exact Prod.ext ht' hl) (hb'.trans hc.symm)
      · exact (h2 _ _ _ _ (by rw [hu']; exact Prod.ext ht' hl) (hb'.trans hc'.symm)).trans huc.symm
    exact (h5 t b rfl rfl).trans (h5 t' b' ht.symm hb.symm).symm
  -- the edges of the graph
  have h6 : ∀ (e : Fin g × Fin 4) (c : Fin 4), c ≠ e.2 → ∃ t b t' b', (octa t).1.1 = e.1 ∧
      vert t b = strandBetween e.2 c ∧ (octa t').1.1 = (D.partner e).1 ∧
      vert t' b' = strandBetween (D.partner e).2 (D.gluing e c) ∧
      Quot.mk T.VertexStep (t, b) = Quot.mk _ (t', b') := by
    rintro ⟨v, i⟩ c hc
    obtain ⟨k, x, hx, hi⟩ : ∃ k x, (x = Fin.castLE (by decide) (d (v, false)) ∨
        x = Fin.castLE (by decide) (d (v, false)) + 3) ∧
        (corners (d (v, false)) k).erase x = strandsAt i := by
      clear hc
      generalize d (v, false) = p
      revert p i
      decide
    set t := octa.symm ((v, false), k) with ht
    have ht' : octa t = ((v, false), k) := by simp [ht]
    obtain ⟨a, ha⟩ := hvert t x (by rcases hx with rfl | rfl <;> simp [ht', corners])
    have hs : strandBetween i c ∈ (corners (d (v, false)) k).erase x :=
      hi ▸ Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩)
    obtain ⟨b, hb⟩ := hvert t (strandBetween i c) (by rw [ht']; exact Finset.mem_of_mem_erase hs)
    have hba : b ≠ a := by
      rintro rfl
      exact Finset.ne_of_mem_erase hs (hb.symm.trans ha)
    obtain ⟨hn, hl⟩ := (((h t).2.2.2 a).2 (by rw [ha, ht']; exact hx)).1 i
      (by rw [hface, ht', ha]; exact hi)
    refine ⟨t, b, (T.neighbourSide t a).1, T.gluingPerm t a b, by rw [ht'], hb, ?_, ?_,
      (mk_neighbour T t hba).symm⟩
    · rw [hn, ht']
    · rw [hl b hba c hc hb, ht']
  have h7 : ∀ x : Fin g × Fin 6, ∃ y : T.Tet × Fin 4,
      (octa y.1).1.1 = x.1 ∧ vert y.1 y.2 = x.2 := by
    rintro ⟨v, s⟩
    obtain ⟨t, b, -, -, ht, -, hb, -⟩ := h3 v s
    exact ⟨(t, b), by rw [ht], hb⟩
  choose y hv hb using h7
  refine ⟨⟨Quot.lift (fun x => D.regionAt (octa x.1).1.1 (vert x.1 x.2)) ?_,
    Quot.lift (fun x => Quot.mk _ (y x)) ?_, ?_, ?_⟩⟩
  · rintro ⟨t, b⟩ y ⟨f, hx, hb, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, T.side (f, false) = (t, a) :=
      ⟨(T.side (f, false)).2, Prod.ext hx.symm rfl⟩
    have hn : T.neighbourSide t a = T.side (f, true) := by
      simp [GluedTetrahedra.neighbourSide, ← ha]
    have hp : T.gluingPerm t a = T.perm f := by
      simp [GluedTetrahedra.gluingPerm, ← ha]
    have hba : b ≠ a := fun e => hb (by rw [ha]; exact e)
    obtain ⟨h1, h2⟩ := (h t).2.2.2 a
    rw [hn, hp] at h1 h2
    change D.regionAt (octa t).1.1 (vert t b) =
      D.regionAt (octa (T.side (f, true)).1).1.1 (vert (T.side (f, true)).1 (T.perm f b))
    by_cases hd : vert t a = Fin.castLE (by decide) (d (octa t).1) ∨
        vert t a = Fin.castLE (by decide) (d (octa t).1) + 3
    · obtain ⟨h3, h4⟩ := h2 hd
      by_cases hs : ∃ i, (Finset.univ.erase a).image (vert t) = strandsAt i
      · obtain ⟨i, hi⟩ := hs
        obtain ⟨h5, h6⟩ := h3 i hi
        obtain ⟨c, hc, hbc⟩ := Finset.mem_image.1 (hi ▸ Finset.mem_image_of_mem (vert t)
          (Finset.mem_erase.2 ⟨hba, Finset.mem_univ b⟩))
        have hci : c ≠ i := (Finset.mem_erase.1 hc).1
        rw [h5, h6 b hba c hci hbc.symm, ← hbc]
        exact Quot.sound ⟨_, c, hci, rfl, rfl⟩
      · obtain ⟨h5, h6⟩ := h4 fun i hi => hs ⟨i, hi⟩
        rw [h5, h6 b hba]
    · obtain ⟨h5, h6⟩ := h1 (fun e => hd (.inl e)) fun e => hd (.inr e)
      rw [h5, h6 b hba]
  · rintro _ _ ⟨e, c, hc, rfl, rfl⟩
    obtain ⟨u, x, u', x', hu, hx, hu', hx', hux⟩ := h6 e c hc
    exact (h4 _ _ _ _ ((hv (_, _)).trans hu.symm) ((hb (_, _)).trans hx.symm)).trans
      (hux.trans (h4 _ _ _ _ (hu'.trans (hv (_, _)).symm) (hx'.trans (hb (_, _)).symm)))
  · rintro ⟨u, x⟩
    exact h4 _ _ _ _ (hv _) (hb _)
  · rintro ⟨x⟩
    change D.regionAt _ _ = D.regionAt x.1 x.2
    rw [hv, hb]

/-- Non-example: the triangulation that splits the link of one block with three components does
not split every link of one block.  It has three cusps, and with both gluings `(0 1)(2 3)` there are
four components. -/
theorem exists_link_not_split : ∃ D : FundamentalShadowLink 1, ∀ z : triangulation.Tet → ℂ,
    ¬D.IsOctahedralSplitting triangulation z := by
  let D : FundamentalShadowLink 1 :=
    { partner := fun e => (e.1, ![1, 0, 3, 2] e.2)
      gluing := fun _ => Equiv.swap 0 1 * Equiv.swap 2 3
      partner_partner := by decide
      partner_ne := by decide
      gluing_apply := by decide
      gluing_partner := by decide
      connected := fun v w => Subsingleton.elim v w ▸ Relation.ReflTransGen.refl
      pos := Nat.one_pos }
  refine ⟨D, fun z h => ?_⟩
  obtain ⟨e⟩ := nonempty_cusp_equiv_region example_oneBlock
  obtain ⟨e'⟩ := nonempty_cusp_equiv_region h
  let f : Fin 3 → link₁.Region := fun k => Quot.mk _ (0, ![0, 1, 3] k)
  have hf : Function.Surjective f := by
    rintro ⟨v, s⟩
    obtain rfl := Subsingleton.elim 0 v
    have h12 : (Quot.mk _ (0, 1) : link₁.Region) = Quot.mk _ (0, 2) :=
      Quot.sound ⟨(0, 2), 0, by decide, rfl, rfl⟩
    have h15 : (Quot.mk _ (0, 1) : link₁.Region) = Quot.mk _ (0, 5) :=
      Quot.sound ⟨(0, 0), 2, by decide, rfl, rfl⟩
    have h24 : (Quot.mk _ (0, 2) : link₁.Region) = Quot.mk _ (0, 4) :=
      Quot.sound ⟨(0, 0), 3, by decide, rfl, rfl⟩
    fin_cases s
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨1, h12⟩, ⟨2, rfl⟩, ⟨1, h12.trans h24⟩, ⟨1, h15⟩]
  let f' : D.Region → Fin 4 := Quot.lift (fun x => ![0, 1, 2, 3, 1, 2] x.2) (by
    rintro _ _ ⟨e, c, hc, rfl, rfl⟩
    revert e c
    decide)
  have hf' : Function.Surjective f' := fun k => ⟨Quot.mk _ (0, ![0, 1, 2, 3] k), by
    revert k
    decide⟩
  have := Fintype.card_le_of_surjective _
    (hf'.comp (e'.surjective.comp (e.symm.surjective.comp hf)))
  simp at this

end FundamentalShadowLink.OctahedralSanity

end
