import Canon.AlgebraicTopology.Spectrum.Tame

universe u v

open CategoryTheory OnePoint Topology CoordinateFree

noncomputable section

namespace TameWidening.CofibrantSpectrum

theorem rank_real : Module.rank ℝ ℝ = 1 :=
  Module.rank_self ℝ

theorem not_isUniverse_real : ¬ IsUniverse ℝ := fun h =>
  Cardinal.one_lt_aleph0.ne (rank_real.symm.trans h.rank_eq_aleph0)

def pointPre : Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet ℝ) where
  space _ := PUnit
  base _ := PUnit.unit
  structureMap _ _ _ := ContinuousMap.const _ PUnit.unit
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

theorem pointPre_isSigmaCofibrant : pointPre.IsSigmaCofibrant := by
  intro V W h T _ t₀ f H hf hH _
  exact ⟨ContinuousMap.const _ t₀, fun _ => hf.symm, fun _ => rfl,
    fun p t => (hH p t (Or.inl rfl)).symm⟩

theorem pointPre_isSpectrum : pointPre.IsSpectrum := by
  intro V W h
  let e : pointPre.space V ≃ₜ
      ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (pointPre.base W) :=
    { toFun := pointPre.adjointStructureMap V W h
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)
      continuous_toFun := (pointPre.structureMap V W h).curry.continuous.subtype_mk _
      continuous_invFun := continuous_const }
  exact e.isHomeomorph

def pointSpectrum : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet ℝ) :=
  ⟨pointPre, pointPre_isSpectrum⟩

theorem pointSpectrum_isSigmaCofibrant : pointSpectrum.IsSigmaCofibrant :=
  ⟨pointSpectrum.obj, 𝟙 _, pointPre_isSigmaCofibrant, fun _ g =>
    ⟨ObjectProperty.homMk g, Category.id_comp _, fun _ hf =>
      ObjectProperty.hom_ext _ ((Category.id_comp _).symm.trans hf)⟩⟩

theorem pointSpectrum_isTame : pointSpectrum.IsTame := by
  have hrefl : ∀ f g : pointSpectrum.obj ⟶ pointSpectrum.obj, f = g →
      Nonempty (Prespectrum.Homotopy f g) := by
    rintro f _ rfl
    exact ⟨{ map := fun V => (f.map V).comp ⟨Prod.snd, continuous_snd⟩
             map_base := fun V _ => f.map_base V
             map_structureMap := fun V W h _ p => f.map_structureMap V W h p
             map_zero := fun _ _ => rfl
             map_one := fun _ _ => rfl }⟩
  exact ⟨pointSpectrum, 𝟙 _, 𝟙 _, pointSpectrum_isSigmaCofibrant,
    hrefl _ _ (by rw [Category.comp_id]), hrefl _ _ (by rw [Category.comp_id])⟩

abbrev RealZero : Type := EuclideanSpace ℝ (Fin 0)

instance : Subsingleton RealZero :=
  ⟨fun _ _ => (EuclideanSpace.equiv (Fin 0) ℝ).injective (Subsingleton.elim _ _)⟩

theorem rank_realZero : Module.rank ℝ RealZero = 0 :=
  rank_subsingleton' ℝ RealZero

theorem not_isUniverse_realZero : ¬ IsUniverse RealZero := fun h =>
  Cardinal.aleph0_ne_zero (h.rank_eq_aleph0.symm.trans rank_realZero)

instance subsingleton_univ_realZero : Subsingleton (IndexingSet.univ : IndexingSet RealZero) :=
  ⟨fun V W => Subtype.ext (Submodule.ext fun x => by
    rw [Subsingleton.elim x 0]; exact ⟨fun _ => W.1.zero_mem, fun _ => V.1.zero_mem⟩)⟩

instance subsingleton_diff_realZero (V W : (IndexingSet.univ : IndexingSet RealZero)) :
    Subsingleton ↥(W.1 ⊓ V.1ᗮ) :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim (a : RealZero) b)⟩

instance discrete_sphere_realZero (V W : (IndexingSet.univ : IndexingSet RealZero)) :
    DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

def linePre : Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet RealZero) where
  space _ := ℝ
  base _ := 0
  structureMap _ _ _ := ⟨fun p => p.2.elim 0 fun _ => p.1,
    continuous_prod_of_discrete_right.2 fun a => by
      induction a using OnePoint.rec with
      | infty => exact continuous_const
      | coe _ => exact continuous_id⟩
  structureMap_base _ _ _ a := by induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

theorem linePre_isSpectrum : linePre.IsSpectrum := by
  intro V W h
  obtain rfl : V = W := Subsingleton.elim V W
  let e : linePre.space V ≃ₜ
      ContinuousMap.BasedMap (∞ : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (linePre.base V) :=
    { toFun := linePre.adjointStructureMap V V h
      invFun := fun φ => φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)
      left_inv := fun x => linePre.structureMap_self V x
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty =>
          exact (linePre.structureMap_infty V V h
            (φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _))).trans φ.2.symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact linePre.structureMap_self V _)
      continuous_toFun := (linePre.structureMap V V h).curry.continuous.subtype_mk _
      continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
  exact e.isHomeomorph

def lineSpectrum : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet RealZero) :=
  ⟨linePre, linePre_isSpectrum⟩

theorem linePre_isSigmaCofibrant : linePre.IsSigmaCofibrant := by
  intro V W h T _ t₀ f H _ hH h0
  obtain rfl : V = W := Subsingleton.elim V W
  refine ⟨⟨fun q => H ((q.1, OnePoint.some 0), q.2), H.continuous.comp
    (((continuous_id.prodMk continuous_const).comp continuous_fst).prodMk continuous_snd)⟩,
    fun y => ?_, fun t => hH _ t (Or.inl rfl), ?_⟩
  · exact (h0 _).trans (congrArg f (linePre.structureMap_self V y))
  · rintro ⟨x, a⟩ t
    induction a using OnePoint.rec with
    | infty =>
      show H ((linePre.structureMap V V h (x, ∞), OnePoint.some 0), t) = H ((x, ∞), t)
      rw [linePre.structureMap_infty]
      exact (hH _ t (Or.inl rfl)).trans (hH _ t (Or.inr rfl)).symm
    | coe c =>
      obtain rfl : c = 0 := Subsingleton.elim c 0
      show H ((linePre.structureMap V V h (x, OnePoint.some 0), OnePoint.some 0), t) = _
      rw [linePre.structureMap_self]

theorem lineSpectrum_isSigmaCofibrant : lineSpectrum.IsSigmaCofibrant :=
  ⟨lineSpectrum.obj, 𝟙 _, linePre_isSigmaCofibrant, fun _ g =>
    ⟨ObjectProperty.homMk g, Category.id_comp _, fun _ hf =>
      ObjectProperty.hom_ext _ ((Category.id_comp _).symm.trans hf)⟩⟩

theorem lineSpectrum_isTame : lineSpectrum.IsTame := by
  have hrefl : ∀ f g : lineSpectrum.obj ⟶ lineSpectrum.obj, f = g →
      Nonempty (Prespectrum.Homotopy f g) := by
    rintro f _ rfl
    exact ⟨{ map := fun V => (f.map V).comp ⟨Prod.snd, continuous_snd⟩
             map_base := fun V _ => f.map_base V
             map_structureMap := fun V W h _ p => f.map_structureMap V W h p
             map_zero := fun _ _ => rfl
             map_one := fun _ _ => rfl }⟩
  exact ⟨lineSpectrum, 𝟙 _, 𝟙 _, lineSpectrum_isSigmaCofibrant,
    hrefl _ _ (by rw [Category.comp_id]), hrefl _ _ (by rw [Category.comp_id])⟩

theorem lineSpectrum_level_nontrivial (V : (IndexingSet.univ : IndexingSet RealZero)) :
    ∃ x y : lineSpectrum.obj.space V, x ≠ y :=
  ⟨(0 : ℝ), (1 : ℝ), (zero_ne_one : (0 : ℝ) ≠ 1)⟩

end TameWidening.CofibrantSpectrum
