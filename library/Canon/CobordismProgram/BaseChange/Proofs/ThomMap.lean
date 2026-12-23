import Canon.CobordismProgram.MadsenTillmann.Proofs.Parts

/-!
# Thom spaces of the complements along maps of the base

A map `f : Y → X` of bases gives a map from the Thom spaces of `θ ∘ f` to those of `θ`, the vectors
staying, and so maps of the parts over subsets.  Off the base point a point of a Thom space has a
point of the base and a vector, continuously, and a family is put together from one given at the
parameters of short vectors and the base point at the others.

## Main definitions

* `CobordismProgram.MadsenTillmann.thomMap θ f n`: the map of Thom spaces.
* `CobordismProgram.MadsenTillmann.partMap θ f j h`: the map of parts, as spectra.
* `CobordismProgram.MadsenTillmann.openPoint θ n`: the point and the vector, off the base point.
-/

open CategoryTheory Set Topology SequentialSpectrum CobordismProgram.StableGluing
open scoped unitInterval

noncomputable section

namespace CobordismProgram.MadsenTillmann

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (θ : C(X, TopCat.infiniteGrassmannian d)) (f : C(Y, X))

/-- The map of disc bundles of a map of bases. -/
def discMap (n : ℕ) (p : Disc (θ.comp f) n) : Disc θ n :=
  ⟨(f p.1.1, p.1.2), p.2.1, p.2.2.1, p.2.2.2⟩

/-- The map of disc bundles is continuous. -/
theorem continuous_discMap (n : ℕ) : Continuous (discMap θ f n) :=
  ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- The map of Thom spaces of a map of bases. -/
def thomMap (n : ℕ) : C(ThomSpace (θ.comp f) n, ThomSpace θ n) :=
  ⟨Quot.lift (Sum.elim (fun p => ThomSpace.mk θ (discMap θ f n p)) fun _ => ThomSpace.base θ n)
    (by rintro _ _ ⟨p, rfl, rfl, hp⟩; exact ThomSpace.mk_eq_base θ hp),
    continuous_quot_lift _ (continuous_sum_dom.2
      ⟨continuous_quot_mk.comp (continuous_inl.comp (continuous_discMap θ f n)), continuous_const⟩)⟩

/-- The map of Thom spaces keeps lengths. -/
theorem radius_thomMap {n : ℕ} (z : ThomSpace (θ.comp f) n) :
    radius θ n (thomMap θ f n z) = radius (θ.comp f) n z := by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z <;> rfl

/-- The map of Thom spaces commutes with stretching. -/
theorem thomMap_stretch {n : ℕ} (l : {l : ℝ // 1 ≤ l}) (z : ThomSpace (θ.comp f) n) :
    thomMap θ f n (stretch (θ.comp f) (l, z)) = stretch θ (l, thomMap θ f n z) := by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z <;> rfl

/-- The map of Thom spaces takes parts to parts. -/
theorem thomMap_mem_part {S : Set Y} {T : Set X} (h : MapsTo f S T) {n : ℕ}
    {z : ThomSpace (θ.comp f) n} (hz : z ∈ part (θ.comp f) S n) :
    thomMap θ f n z ∈ part θ T n := by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
  · exact hz.imp (fun hp => h hp) id
  · trivial

/-- The map of the parts over subsets along a map of bases. -/
def partMap (j : ℕ) {S : Set Y} {T : Set X} (h : MapsTo f S T) :
    partSpectrum (θ.comp f) j S ⟶ partSpectrum θ j T where
  app k := ⟨fun z => ⟨thomMap θ f (j + k) z.1, thomMap_mem_part θ f h z.2⟩,
    ((thomMap θ f (j + k)).continuous.comp continuous_subtype_val).subtype_mk _⟩
  app_base _ := rfl
  app_structMap _ t z := Subtype.ext (by
    obtain ⟨z, hz⟩ := z
    obtain ⟨p | u, rfl⟩ := Quot.exists_rep z <;> rfl)

/-! ### Points off the base point -/

variable {θ}

/-- The classes of the vectors of length less than one form an open part of the Thom space. -/
theorem isOpenEmbedding_mk (n : ℕ) :
    IsOpenEmbedding fun p : {p : Disc θ n // ‖p.1.2‖ < 1} => ThomSpace.mk θ p.1 := by
  refine .of_continuous_injective_isOpenMap
    (continuous_quot_mk.comp (continuous_inl.comp continuous_subtype_val)) (fun p p' h => ?_) ?_
  · classical
    let key : ThomSpace θ n → Option (X × EuclideanSpace ℝ (Fin n)) :=
      Quot.lift (Sum.elim (fun q => if ‖q.1.2‖ < 1 then some q.1 else none) fun _ => none)
        (by rintro _ _ ⟨q, rfl, rfl, hq⟩; simp [hq])
    have h' : (if ‖p.1.1.2‖ < 1 then some p.1.1 else none) =
        if ‖p'.1.1.2‖ < 1 then some p'.1.1 else none := congrArg key h
    rw [if_pos p.2, if_pos p'.2] at h'
    exact Subtype.ext (Subtype.ext (Option.some.inj h'))
  intro U hU
  refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
  · have hopen : IsOpen {p : Disc θ n | ‖p.1.2‖ < 1} :=
      isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
    refine (congrArg IsOpen ?_).mp (hopen.isOpenMap_subtype_val U hU)
    ext q
    refine ⟨fun ⟨p, hp, e⟩ => ⟨p, hp, e ▸ rfl⟩, fun ⟨p, hp, e⟩ => ?_⟩
    have hr : ‖p.1.1.2‖ = ‖q.1.2‖ := congrArg (radius θ n) e
    refine ⟨p, hp, ?_⟩
    classical
    let key : ThomSpace θ n → Option (Disc θ n) :=
      Quot.lift (Sum.elim (fun q => if ‖q.1.2‖ < 1 then some q else none) fun _ => none)
        (by rintro _ _ ⟨q, rfl, rfl, hq⟩; simp [hq])
    have h' : (if ‖p.1.1.2‖ < 1 then some p.1 else none) =
        if ‖q.1.2‖ < 1 then some q else none := congrArg key e
    rw [if_pos p.2, if_pos (hr ▸ p.2)] at h'
    exact Option.some.inj h'
  · exact isOpen_discrete _

/-- A point of radius less than one is the class of one vector of length less than one. -/
theorem exists_mk_eq {n : ℕ} {z : ThomSpace θ n} (h : radius θ n z < 1) :
    ∃ p : {p : Disc θ n // ‖p.1.2‖ < 1}, ThomSpace.mk θ p.1 = z := by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
  · exact ⟨⟨p, h⟩, rfl⟩
  · exact absurd h (lt_irrefl 1)

variable (θ)

/-- The point of the disc bundle of a point off the base point. -/
def openPoint (n : ℕ) : C({z : ThomSpace θ n // radius θ n z < 1}, Disc θ n) :=
  ⟨fun z => ((isOpenEmbedding_mk n).isEmbedding.toHomeomorph.symm ⟨z.1, exists_mk_eq z.2⟩).1,
    continuous_subtype_val.comp ((Homeomorph.continuous _).comp
      (continuous_subtype_val.subtype_mk _))⟩

variable {θ}

/-- A point off the base point is the class of its point of the disc bundle. -/
theorem mk_openPoint {n : ℕ} (z : {z : ThomSpace θ n // radius θ n z < 1}) :
    ThomSpace.mk θ (openPoint θ n z) = z.1 :=
  congrArg Subtype.val
    ((isOpenEmbedding_mk n).isEmbedding.toHomeomorph.apply_symm_apply ⟨z.1, exists_mk_eq z.2⟩)

/-- The length of the vector of a point off the base point. -/
theorem norm_openPoint {n : ℕ} (z : {z : ThomSpace θ n // radius θ n z < 1}) :
    ‖(openPoint θ n z).1.2‖ = radius θ n z.1 :=
  congrArg (radius θ n) (mk_openPoint z)

/-- The point of a class of a vector of length less than one is that vector. -/
theorem openPoint_eq {n : ℕ} (p : Disc θ n) (hp : ‖p.1.2‖ < 1) :
    openPoint θ n ⟨ThomSpace.mk θ p, hp⟩ = p :=
  congrArg Subtype.val ((isOpenEmbedding_mk n).injective
    (a₁ := (isOpenEmbedding_mk n).isEmbedding.toHomeomorph.symm
      ⟨ThomSpace.mk θ p, exists_mk_eq (z := ThomSpace.mk θ p) hp⟩)
    (a₂ := ⟨p, hp⟩) (mk_openPoint ⟨ThomSpace.mk θ p, hp⟩))

/-- A point off the base point lies in a part exactly when its point of the base does. -/
theorem mem_part_iff {T : Set X} {n : ℕ} (z : {z : ThomSpace θ n // radius θ n z < 1}) :
    z.1 ∈ part θ T n ↔ (openPoint θ n z).1.1 ∈ T := by
  conv_lhs => rw [← mk_openPoint z]
  refine ⟨fun h => ?_, fun h => Or.inl h⟩
  have hz : (openPoint θ n z).1.1 ∈ T ∨ ‖(openPoint θ n z).1.2‖ = 1 := h
  exact hz.resolve_right (by rw [norm_openPoint]; exact z.2.ne)

/-- The point of the image under a map of bases. -/
theorem openPoint_thomMap {n : ℕ} (z : {z : ThomSpace (θ.comp f) n // radius (θ.comp f) n z < 1}) :
    openPoint θ n ⟨thomMap θ f n z.1, (radius_thomMap θ f z.1).trans_lt z.2⟩ =
      discMap θ f n (openPoint (θ.comp f) n z) := by
  have e : thomMap θ f n z.1 = ThomSpace.mk θ (discMap θ f n (openPoint (θ.comp f) n z)) :=
    congrArg (thomMap θ f n) (mk_openPoint z).symm
  simp only [e]
  exact openPoint_eq (θ := θ) (discMap θ f n (openPoint (θ.comp f) n z))
    ((norm_openPoint z).trans_lt z.2)

/-- The point of a suspended point lies over the point it comes from, and its vector is no
shorter. -/
theorem openPoint_structFun {n : ℕ} (t : I) (z : ThomSpace θ n)
    (h : radius θ (n + 1) (structFun θ (t, z)) < 1) :
    ∃ h' : radius θ n z < 1, radius θ n z ≤ radius θ (n + 1) (structFun θ (t, z)) ∧
      (openPoint θ (n + 1) ⟨structFun θ (t, z), h⟩).1.1 = (openPoint θ n ⟨z, h'⟩).1.1 := by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
  · have h₁ : ‖(raise θ t p).1.2‖ < 1 := h
    have hle : ‖p.1.2‖ ≤ ‖(raise θ t p).1.2‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      show ‖p.1.2‖ ^ 2 ≤ ‖raiseVector t p.1.2‖ ^ 2
      rw [norm_raiseVector_sq]
      nlinarith [mul_nonneg (sq_nonneg (2 * (t : ℝ) - 1))
        (show 0 ≤ 1 - ‖p.1.2‖ ^ 2 by nlinarith [p.2.2.2, norm_nonneg p.1.2])]
    refine ⟨hle.trans_lt h₁, hle, ?_⟩
    exact (congrArg (fun q : Disc θ (n + 1) => q.1.1) (openPoint_eq (raise θ t p) h₁)).trans
      (congrArg (fun q : Disc θ n => q.1.1) (openPoint_eq p (hle.trans_lt h₁))).symm
  · exact absurd h (lt_irrefl 1)

/-- A point at least half way is stretched by two to the base point. -/
theorem stretch_two_eq_base {n : ℕ} {z : ThomSpace θ n} (h : 1 / 2 ≤ radius θ n z) :
    stretch θ (⟨2, one_le_two⟩, z) = ThomSpace.base θ n := by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
  · exact ThomSpace.mk_eq_base θ (norm_stretchDisc_eq_one θ _
      (show (1 : ℝ) ≤ 2 * ‖p.1.2‖ by have := (show 1 / 2 ≤ ‖p.1.2‖ from h); linarith))
  · rfl

/-! ### Putting a family together -/

/-- A family given where a function is at most `c`, and equal to a point where it is `c`, extends by
that point. -/
theorem exists_glue {K Z : Type*} [TopologicalSpace K] [TopologicalSpace Z] {r : K → ℝ}
    (hr : Continuous r) (c : ℝ) (g : C({k // r k ≤ c}, Z)) (b : Z)
    (hg : ∀ k : {k // r k ≤ c}, r k = c → g k = b) :
    ∃ G : C(K, Z), (∀ k : {k // r k ≤ c}, G k = g k) ∧ ∀ k, c ≤ r k → G k = b := by
  classical
  let F : K → Z := fun k => if h : r k ≤ c then g ⟨k, h⟩ else b
  have hb : ∀ k, c ≤ r k → F k = b := fun k hk => by
    by_cases h : r k ≤ c
    · exact (dif_pos h).trans (hg _ (le_antisymm h hk))
    · exact dif_neg h
  have hF : Continuous F := by
    rw [← continuousOn_univ, show (univ : Set K) = {k | r k ≤ c} ∪ {k | c ≤ r k} from
      (eq_univ_of_forall fun k => show r k ≤ c ∨ c ≤ r k from le_total _ _).symm]
    refine ContinuousOn.union_of_isClosed ?_ ((continuousOn_const (c := b)).congr hb)
      (isClosed_le hr continuous_const) (isClosed_le continuous_const hr)
    rw [continuousOn_iff_continuous_domRestrict]
    refine g.continuous.congr fun k => ?_
    simp only [domRestrict_apply, F, dif_pos (show r k.1 ≤ c from k.2)]
  exact ⟨⟨F, hF⟩, fun k => dif_pos k.2, hb⟩

end CobordismProgram.MadsenTillmann
