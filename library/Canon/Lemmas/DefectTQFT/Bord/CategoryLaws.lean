/-
The laws of the category of decorated bordisms, before passing to classes.
-/
import Canon.Lemmas.DefectTQFT.Bord.Renumber
import Canon.Lemmas.DefectTQFT.Bord.TensorEnds

/-!
# The laws behind the category

* `DefectTQFT.Prebordism.CollarEquiv`: isomorphism of the collared prebordisms, with its
  congruence, unit and twist laws.
* `twistIn`, `twistOut`: a prebordism with an end read on a renumbered object.
* `isoRelEnds_tensor_comp`, `isoRelEnds_tensor_cylinder`: disjoint union is functorial.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M M' M'' N N' P P' Q : DefectObj D}

namespace Prebordism

theorem HasEnds.collared {W : Prebordism M N} (hW : W.HasEnds) : W.collared.HasEnds :=
  ((hasEnds_cylinder M).comp hW).comp (hasEnds_cylinder N)

/-- The relation between prebordisms by which their classes are formed. -/
def CollarEquiv (W W' : Prebordism M N) : Prop := W.collared.IsoRelEnds W'.collared

theorem CollarEquiv.symm {W W' : Prebordism M N} (h : W.CollarEquiv W') : W'.CollarEquiv W :=
  IsoRelEnds.symm h

theorem CollarEquiv.trans {W W' W'' : Prebordism M N} (h : W.CollarEquiv W')
    (h' : W'.CollarEquiv W'') : W.CollarEquiv W'' :=
  IsoRelEnds.trans h h'

theorem CollarEquiv.refl {W : Prebordism M N} (hW : W.HasEnds) : W.CollarEquiv W :=
  IsoRelEnds.refl hW.collared

/-- Isomorphic prebordisms are related. -/
theorem CollarEquiv.of_iso {W W' : Prebordism M N} (hW : W.HasEnds) (hW' : W'.HasEnds)
    (h : W.IsoRelEnds W') : W.CollarEquiv W' :=
  have hM := hasEnds_cylinder M
  have hN := hasEnds_cylinder N
  IsoRelEnds.comp (hM.comp hW) (hM.comp hW') hN hN
    (IsoRelEnds.comp hM hM hW hW' (.refl hM) h) (.refl hN)

/-- The collared composite is the composite of the collared parts. -/
theorem isoRelEnds_collared_comp {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds)
    (hV : V.HasEnds) : (W.comp V).collared.IsoRelEnds (W.collared.comp V.collared) := by
  have hM := hasEnds_cylinder M
  have hN := hasEnds_cylinder N
  have hP := hasEnds_cylinder P
  have hWN := hW.comp hN
  have hNV := hN.comp hV
  have h3 : (W.comp V).IsoRelEnds ((W.comp (cylinder N)).comp ((cylinder N).comp V)) :=
    ((isoRelEnds_absorb hW hV).symm.trans (IsoRelEnds.comp hW hW hNV (hN.comp hNV) (.refl hW)
      (isoRelEnds_absorb hN hV).symm)).trans (isoRelEnds_comp_assoc hW hN hNV).symm
  have h4 : (W.comp V).collared.IsoRelEnds
      (((cylinder M).comp ((W.comp (cylinder N)).comp ((cylinder N).comp V))).comp (cylinder P)) :=
    IsoRelEnds.comp (hM.comp (hW.comp hV)) (hM.comp (hWN.comp hNV)) hP hP
      (IsoRelEnds.comp hM hM (hW.comp hV) (hWN.comp hNV) (.refl hM) h3) (.refl hP)
  refine h4.trans ((IsoRelEnds.comp (hM.comp (hWN.comp hNV)) ((hM.comp hWN).comp hNV) hP hP
    (isoRelEnds_comp_assoc hM hWN hNV).symm (.refl hP)).trans ?_)
  refine (isoRelEnds_comp_assoc (hM.comp hWN) hNV hP).trans ?_
  exact IsoRelEnds.comp (hM.comp hWN) hW.collared (hNV.comp hP) hV.collared
    (isoRelEnds_comp_assoc hM hW hN).symm (.refl (hNV.comp hP))

/-- Composition respects the relation. -/
theorem CollarEquiv.comp {W W' : Prebordism M N} {V V' : Prebordism N P} (hW : W.HasEnds)
    (hW' : W'.HasEnds) (hV : V.HasEnds) (hV' : V'.HasEnds) (h : W.CollarEquiv W')
    (h' : V.CollarEquiv V') : (W.comp V).CollarEquiv (W'.comp V') :=
  (isoRelEnds_collared_comp hW hV).trans
    ((IsoRelEnds.comp hW.collared hW'.collared hV.collared hV'.collared h h').trans
      (isoRelEnds_collared_comp hW' hV').symm)

/-- The cylinder is neutral on the left. -/
theorem cylinder_comp_collarEquiv {W : Prebordism M N} (hW : W.HasEnds) :
    ((cylinder M).comp W).CollarEquiv W :=
  have hM := hasEnds_cylinder M
  have hN := hasEnds_cylinder N
  IsoRelEnds.comp (hM.comp (hM.comp hW)) (hM.comp hW) hN hN (isoRelEnds_absorb hM hW) (.refl hN)

/-- The cylinder is neutral on the right. -/
theorem comp_cylinder_collarEquiv {W : Prebordism M N} (hW : W.HasEnds) :
    (W.comp (cylinder N)).CollarEquiv W :=
  have hM := hasEnds_cylinder M
  have hN := hasEnds_cylinder N
  (IsoRelEnds.comp (hM.comp (hW.comp hN)) ((hM.comp hW).comp hN) hN hN
      (isoRelEnds_comp_assoc hM hW hN).symm (.refl hN)).trans
    ((isoRelEnds_comp_assoc (hM.comp hW) hN hN).trans
      (IsoRelEnds.comp (hM.comp hW) (hM.comp hW) (hN.comp hN) hN (.refl (hM.comp hW))
        (isoRelEnds_cylinder_comp_cylinder N)))

/-! ### Ends read on renumbered objects -/

/-- The incoming end read on `M`, sent to the old one by `f`. -/
def twistIn (W : Prebordism N P) (M : DefectObj D) (f : ℕ → ℕ) : Prebordism M P :=
  .mk W.complex (fun v => W.inMap (f v)) W.outMap

/-- The outgoing end read on `N'`, a renumbering of the old one by `f`. -/
def twistOut (W : Prebordism M N) (N' : DefectObj D) (f : ℕ → ℕ) : Prebordism M N' :=
  .mk W.complex W.inMap fun w => W.outMap (Function.invFunOn f N.complex.vertices w)

variable {f g : ℕ → ℕ}

theorem exists_eq_of_mem_vertices (hf : Set.InjOn f N.complex.vertices)
    (hN : N'.complex = N.complex.map f) {w : ℕ} (hw : w ∈ N'.complex.vertices) :
    ∃ v ∈ N.complex.vertices, f v = w := by
  rw [hN, vertices_map hf] at hw
  exact hw

theorem HasEnds.twistIn {W : Prebordism N' P} (hW : W.HasEnds)
    (hf : Set.InjOn f N.complex.vertices) (hN : N'.complex = N.complex.map f) :
    (W.twistIn N f).HasEnds where
  injOn_in v hv w hw h := by
    have hm : ∀ x ∈ N.complex.vertices, f x ∈ N'.complex.vertices := fun x hx => by
      rw [hN, vertices_map hf]; exact ⟨x, hx, rfl⟩
    exact hf hv hw (hW.injOn_in (hm v hv) (hm w hw) h)
  injOn_out := hW.injOn_out
  label_in s hs := by
    have h := hW.label_in (s.image f) (by rw [hN, mem_faces_map hf]; exact ⟨s, hs, rfl⟩)
    rw [hN, label_map_image hf (subset_vertexFinset hs), image_image] at h
    exact h
  label_out := hW.label_out
  disjoint_ends := hW.disjoint_ends.mono_left (by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨f v, by rw [hN, vertices_map hf]; exact ⟨v, hv, rfl⟩, rfl⟩)

theorem HasEnds.twistOut {W : Prebordism M N} (hW : W.HasEnds)
    (hf : Set.InjOn f N.complex.vertices) (hN : N'.complex = N.complex.map f) :
    (W.twistOut N' f).HasEnds where
  injOn_in := hW.injOn_in
  injOn_out a ha b hb h := by
    obtain ⟨v, hv, rfl⟩ := exists_eq_of_mem_vertices hf hN ha
    obtain ⟨w, hw, rfl⟩ := exists_eq_of_mem_vertices hf hN hb
    simp only [Prebordism.twistOut, hf.leftInvOn_invFunOn hv, hf.leftInvOn_invFunOn hw,
        Prebordism.outMap_mk] at h
    rw [hW.injOn_out hv hw h]
  label_in := hW.label_in
  label_out t ht := by
    rw [hN] at ht
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map ht
    rw [hN, label_map_image hf (subset_vertexFinset hs), image_image]
    refine Eq.trans (congrArg _ (image_congr fun v hv => ?_)) (hW.label_out s hs)
    simp only [Function.comp_apply, Prebordism.twistOut,
      hf.leftInvOn_invFunOn (mem_vertices_of_mem hs hv), Prebordism.outMap_mk]
  disjoint_ends := hW.disjoint_ends.mono_right (by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, hv, rfl⟩ := exists_eq_of_mem_vertices hf hN hw
    exact ⟨v, hv, by simp only [Prebordism.twistOut, hf.leftInvOn_invFunOn hv,
        Prebordism.outMap_mk]⟩)

theorem faces_map_eq_image {K : StratifiedComplex D.Label 1} (hf : Set.InjOn f K.vertices) :
    (K.map f).faces = (fun t => t.image f) '' K.faces := by
  ext t
  rw [mem_faces_map hf]
  rfl

theorem IsoRelEnds.twistIn {W W' : Prebordism N' P} (h : W.IsoRelEnds W')
    (hf : Set.InjOn f N.complex.vertices) (hN : N'.complex = N.complex.map f) :
    (W.twistIn N f).IsoRelEnds (W'.twistIn N f) := by
  obtain ⟨e, hi, ho⟩ := h
  rw [show N'.complex.faces = (N.complex.map f).faces by rw [hN]] at hi
  exact ⟨e, Iso.Fixes.comp_image (m := W.inMap) (m' := W'.inMap) hf hi, ho⟩

theorem IsoRelEnds.twistOut {W W' : Prebordism M N} (h : W.IsoRelEnds W')
    (hf : Set.InjOn f N.complex.vertices) (hN : N'.complex = N.complex.map f) :
    (W.twistOut N' f).IsoRelEnds (W'.twistOut N' f) := by
  obtain ⟨e, hi, ho⟩ := h
  refine ⟨e, hi, ?_⟩
  rw [show N'.complex.faces = (fun t => t.image f) '' N.complex.faces by
    rw [hN, faces_map_eq_image hf]]
  refine Iso.Fixes.image (ho.congr (fun s hs v hv => ?_) fun s hs v hv => ?_) fun t ht =>
    hf.mono (coe_subset_vertices ht) <;>
  · simp only [Function.comp_apply, Prebordism.twistOut,
      hf.leftInvOn_invFunOn (mem_vertices_of_mem hs hv), Prebordism.outMap_mk]

/-- Cylinders read on renumbered objects, from either side. -/
theorem isoRelEnds_twistOut_cylinder (hf : Set.InjOn f N.complex.vertices)
    (hN : N'.complex = N.complex.map f) :
    ((cylinder N).twistOut N' f).IsoRelEnds ((cylinder N').twistIn N f) := by
  obtain ⟨e, hi, ho⟩ := exists_iso_prism_renumber hf hN
  refine ⟨e, hi, ?_⟩
  rw [show N'.complex.faces = (fun t => t.image f) '' N.complex.faces by
    rw [hN, faces_map_eq_image hf]]
  refine Iso.Fixes.image (ho.congr (fun s hs v hv => ?_) fun s hs v hv => ?_) fun t ht =>
    hf.mono (coe_subset_vertices ht)
  · simp only [Function.comp_apply, Prebordism.twistOut, cylinder,
      hf.leftInvOn_invFunOn (mem_vertices_of_mem hs hv), Prebordism.complex_mk,
          Prebordism.inMap_mk, Prebordism.outMap_mk]
  · rfl

/-- A renumbering moves through a glued end. -/
theorem isoRelEnds_twist_middle {W : Prebordism M N} {V : Prebordism N' P} (hW : W.HasEnds)
    (hV : V.HasEnds) (hf : Set.InjOn f N.complex.vertices)
    (hN : N'.complex = N.complex.map f) :
    ((W.twistOut N' f).comp V).IsoRelEnds (W.comp (V.twistIn N f)) := by
  have hW₁ := hW.twistOut hf hN
  have hV₂ := hV.twistIn hf hN
  obtain ⟨e, hi, ho⟩ := exists_iso_prism_renumber hf hN
  obtain ⟨a, hai, hao⟩ := IsoRelEnds.refl hW
  obtain ⟨b, hbi, hbo⟩ := IsoRelEnds.refl hV
  obtain ⟨a', ha'⟩ := exists_fixes_map a (injOn_three _) (injOn_three _)
  obtain ⟨b', hb'⟩ := exists_fixes_map b (injOn_three_add_two _) (injOn_three_add_two _)
  obtain ⟨m, hm⟩ := exists_fixes_map e.symm (injOn_collarMap hW₁ hV) (injOn_collarMap hW hV₂)
  have hB : N'.complex.faces = (fun t => t.image f) '' N.complex.faces := by
    rw [hN, faces_map_eq_image hf]
  have back : ∀ {A C : StratifiedComplex D.Label 0} {r r' : ℕ → ℕ},
      MeetAlong A C N'.complex.faces r → (∀ v ∈ N.complex.vertices, r (f v) = r' v) →
      MeetAlong A C N.complex.faces r' := fun {A C r r'} h hr => by
    refine ⟨fun s hA hC => ?_, h.label_eq, h.orient_eq⟩
    obtain ⟨t, ht, hts, hinj⟩ := h.exists_image s hA hC
    rw [hB] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := ht
    have hV₀ := coe_subset_vertices ht₀
    refine ⟨t₀, ht₀, ?_, fun x hx y hy hxy => ?_⟩
    · rw [← hts, image_image]
      exact image_congr fun v hv => (hr v (hV₀ hv)).symm
    · refine hf (hV₀ hx) (hV₀ hy) (hinj (mem_coe.2 (mem_image_of_mem f hx))
        (mem_coe.2 (mem_image_of_mem f hy)) ?_)
      rw [hr x (hV₀ hx), hr y (hV₀ hy), hxy]
  have hl := back (meet_left hW₁ hV) (r' := fun v => 3 * W.outMap v) fun v hv => by
    simp only [Prebordism.twistOut, hf.leftInvOn_invFunOn hv, Prebordism.outMap_mk]
  have hr := back (meet_right hW₁ hV) (r' := fun v => 3 * V.inMap (f v) + 2) fun _ _ => rfl
  have hlow : m.Fixes N.complex.faces (fun v => 3 * W.outMap v) fun v => 3 * W.outMap v :=
    (hm _ _ _ hi.symm).congr
      (fun s hs v hv => by
        show collarMap (W.twistOut N' f) V (3 * f v) = _
        rw [collarMap_low _ V (by omega), show 3 * f v / 3 = f v by omega]
        simp only [Prebordism.twistOut, hf.leftInvOn_invFunOn (mem_vertices_of_mem hs hv),
            Prebordism.outMap_mk])
      fun _ _ v _ => by
        show collarMap W (V.twistIn N f) (3 * v) = _
        rw [collarMap_low W _ (by omega), show 3 * v / 3 = v by omega]
  have hhigh : m.Fixes N.complex.faces (fun v => 3 * V.inMap (f v) + 2)
      fun v => 3 * V.inMap (f v) + 2 :=
    (hm _ _ _ ho.symm).congr
      (fun _ _ v _ => by
        show collarMap (W.twistOut N' f) V (3 * f v + 2) = _
        rw [collarMap_high _ V (by omega), show (3 * f v + 2) / 3 = f v by omega])
      fun _ _ v _ => by
        show collarMap W (V.twistIn N f) (3 * v + 2) = _
        rw [collarMap_high W _ (by omega), show (3 * v + 2) / 3 = v by omega]
        rfl
  rw [show N'.complex.faces = (N.complex.map f).faces by rw [hN]] at hbi
  obtain ⟨u, hu⟩ := exists_fixes_union hl (meet_left hW hV₂) a' m (ha' _ _ _ hao) hlow
  obtain ⟨u', hu'⟩ := exists_fixes_union hr (meet_right hW hV₂) u b'
    (hu _ _ _ (Or.inr hhigh)) (hb' _ _ _ (hbi.comp_image hf))
  exact ⟨u', hu' _ _ _ (Or.inl (hu _ _ _ (Or.inl (ha' _ _ _ hai)))),
    hu' _ _ _ (Or.inr (hb' _ _ _ hbo))⟩

/-- Gluing on the left commutes with reading the outgoing end elsewhere. -/
theorem comp_twistOut (W : Prebordism M N) (V : Prebordism N P) (P' : DefectObj D) (f : ℕ → ℕ) :
    W.comp (V.twistOut P' f) = (W.comp V).twistOut P' f :=
  Prebordism.ext rfl rfl rfl

/-- Gluing on the right commutes with reading the incoming end elsewhere. -/
theorem twistIn_comp (V : Prebordism N P) (U : Prebordism P Q) (f : ℕ → ℕ) :
    (V.twistIn M f).comp U = (V.comp U).twistIn M f :=
  Prebordism.ext rfl rfl rfl

/-- A renumbering cylinder is a cylinder with its outgoing end read elsewhere. -/
theorem renumber_eq_twistOut (N N' : DefectObj D) (f : ℕ → ℕ) :
    renumber N N' f = (cylinder N).twistOut N' f :=
  Prebordism.ext rfl rfl rfl

/-- Prebordisms on one complex with the same ends are isomorphic. -/
theorem isoRelEnds_of_eqOn {W W' : Prebordism M N} (hW : W.HasEnds)
    (hc : W'.complex = W.complex) (hi : ∀ v ∈ M.complex.vertices, W'.inMap v = W.inMap v)
    (ho : ∀ v ∈ N.complex.vertices, W'.outMap v = W.outMap v) : W.IsoRelEnds W' :=
  isoRelEnds_of_map hW (Set.injOn_id _) (by rw [hc, map_id]) hi ho

theorem isoRelEnds_collared_twistOut {W : Prebordism M N} (hW : W.HasEnds)
    (hf : Set.InjOn f N.complex.vertices) (hN : N'.complex = N.complex.map f) :
    (W.twistOut N' f).collared.IsoRelEnds (W.collared.twistOut N' f) := by
  have hM := hasEnds_cylinder M
  have hC := hasEnds_cylinder N
  have hC' := hasEnds_cylinder N'
  rw [collared, collared, comp_twistOut, ← comp_twistOut ((cylinder M).comp W) (cylinder N) N' f]
  exact (isoRelEnds_twist_middle (hM.comp hW) hC' hf hN).trans
    (IsoRelEnds.comp (hM.comp hW) (hM.comp hW) (hC'.twistIn hf hN) (hC.twistOut hf hN)
      (.refl (hM.comp hW)) (isoRelEnds_twistOut_cylinder hf hN).symm)

theorem isoRelEnds_collared_twistIn {W : Prebordism N' P} (hW : W.HasEnds)
    (hf : Set.InjOn f N.complex.vertices) (hN : N'.complex = N.complex.map f) :
    (W.twistIn N f).collared.IsoRelEnds (W.collared.twistIn N f) := by
  have hC := hasEnds_cylinder N
  have hC' := hasEnds_cylinder N'
  have hP := hasEnds_cylinder P
  rw [collared, collared, ← twistIn_comp ((cylinder N').comp W) (cylinder P) f]
  refine IsoRelEnds.comp (hC.comp (hW.twistIn hf hN)) ((hC'.comp hW).twistIn hf hN) hP hP ?_
    (.refl hP)
  rw [← twistIn_comp]
  exact (isoRelEnds_twist_middle hC hW hf hN).symm.trans
    (IsoRelEnds.comp (hC.twistOut hf hN) (hC'.twistIn hf hN) hW hW
      (isoRelEnds_twistOut_cylinder hf hN) (.refl hW))

theorem CollarEquiv.twistOut {W W' : Prebordism M N} (hW : W.HasEnds) (hW' : W'.HasEnds)
    (h : W.CollarEquiv W') (hf : Set.InjOn f N.complex.vertices)
    (hN : N'.complex = N.complex.map f) : (W.twistOut N' f).CollarEquiv (W'.twistOut N' f) :=
  (isoRelEnds_collared_twistOut hW hf hN).trans
    ((IsoRelEnds.twistOut h hf hN).trans (isoRelEnds_collared_twistOut hW' hf hN).symm)

theorem CollarEquiv.twistIn {W W' : Prebordism N' P} (hW : W.HasEnds) (hW' : W'.HasEnds)
    (h : W.CollarEquiv W') (hf : Set.InjOn f N.complex.vertices)
    (hN : N'.complex = N.complex.map f) : (W.twistIn N f).CollarEquiv (W'.twistIn N f) :=
  (isoRelEnds_collared_twistIn hW hf hN).trans
    ((IsoRelEnds.twistIn h hf hN).trans (isoRelEnds_collared_twistIn hW' hf hN).symm)

theorem HasEnds.renumber (hf : Set.InjOn f N.complex.vertices)
    (hN : N'.complex = N.complex.map f) : (Prebordism.renumber N N' f).HasEnds := by
  rw [renumber_eq_twistOut]
  exact (hasEnds_cylinder N).twistOut hf hN

/-- Gluing a renumbering cylinder before is reading the incoming end through it. -/
theorem renumber_comp_collarEquiv {V : Prebordism N' P} (hV : V.HasEnds)
    (hf : Set.InjOn f N.complex.vertices) (hN : N'.complex = N.complex.map f) :
    ((renumber N N' f).comp V).CollarEquiv (V.twistIn N f) := by
  have hC := hasEnds_cylinder N
  rw [renumber_eq_twistOut]
  exact (CollarEquiv.of_iso ((hC.twistOut hf hN).comp hV) (hC.comp (hV.twistIn hf hN))
    (isoRelEnds_twist_middle hC hV hf hN)).trans
    (cylinder_comp_collarEquiv (hV.twistIn hf hN))

/-- Gluing a renumbering cylinder after is reading the outgoing end through it. -/
theorem comp_renumber_collarEquiv {W : Prebordism M N} (hW : W.HasEnds)
    (hf : Set.InjOn f N.complex.vertices) (hN : N'.complex = N.complex.map f) :
    (W.comp (renumber N N' f)).CollarEquiv (W.twistOut N' f) := by
  rw [renumber_eq_twistOut, comp_twistOut]
  exact (comp_cylinder_collarEquiv hW).twistOut (hW.comp (hasEnds_cylinder N)) hW hf hN

/-- Two renumbering cylinders compose to one. -/
theorem renumber_comp_renumber_collarEquiv (hf : Set.InjOn f M.complex.vertices)
    (hN : N.complex = M.complex.map f) (hg : Set.InjOn g N.complex.vertices)
    (hP : P.complex = N.complex.map g) {h : ℕ → ℕ} (hh : Set.InjOn h M.complex.vertices)
    (hPh : P.complex = M.complex.map h) (he : ∀ v ∈ M.complex.vertices, g (f v) = h v) :
    ((renumber M N f).comp (renumber N P g)).CollarEquiv (renumber M P h) := by
  have hR := HasEnds.renumber hf hN
  refine (comp_renumber_collarEquiv hR hg hP).trans
    (CollarEquiv.of_iso (hR.twistOut hg hP) (HasEnds.renumber hh hPh)
      (isoRelEnds_of_eqOn (hR.twistOut hg hP) rfl (fun _ _ => rfl) fun p hp => ?_))
  obtain ⟨w, hw, rfl⟩ := exists_eq_of_mem_vertices hg hP hp
  obtain ⟨v, hv, rfl⟩ := exists_eq_of_mem_vertices hf hN hw
  simp only [twistOut, renumber, hg.leftInvOn_invFunOn hw, hf.leftInvOn_invFunOn hv,
      Prebordism.complex_mk, Prebordism.inMap_mk, Prebordism.outMap_mk]
  rw [he v hv, hh.leftInvOn_invFunOn hv]

/-- Renumbering by a map that is the identity gives the cylinder. -/
theorem renumber_collarEquiv_cylinder (hf : ∀ v ∈ M.complex.vertices, f v = v) :
    (renumber M M f).CollarEquiv (cylinder M) := by
  have hinj : Set.InjOn f M.complex.vertices := fun v hv w hw h => by
    rwa [hf v hv, hf w hw] at h
  have hM : M.complex = M.complex.map f := by
    rw [map_congr (g := id) (fun v hv => hf v hv) hinj, map_id]
  have hR := HasEnds.renumber hinj hM
  refine CollarEquiv.of_iso hR (hasEnds_cylinder M)
    (isoRelEnds_of_eqOn hR rfl (fun _ _ => rfl) fun v hv => ?_)
  have h := hinj.leftInvOn_invFunOn hv
  rw [hf v hv] at h
  simp only [renumber, cylinder, h, Prebordism.outMap_mk]

end Prebordism

end DefectTQFT

end
