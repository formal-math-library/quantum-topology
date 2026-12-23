/-
The product of a circle and a sphere as a decomposed oriented manifold.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopSums
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Planar
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The product of the circle and the two-sphere

A sphere of the product cuts it to a twice punctured three-sphere, and any two orientations of the
product are carried onto one another by a homeomorphism, since conjugation of the circle reverses
orientation.

* `KneserMilnor.exists_decomposition_of_circle_prod_sphere`
* `KneserMilnor.homeomorphic_of_circle_prod_sphere`
-/

open Set Metric Filter Topology Function TopManifold DoubleModels

noncomputable section

namespace KneserMilnor

universe u

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

private theorem finrank_E3 : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] finrank_E3

/-- The arc of the circle less its point of angle `π`, seen from the line. -/
def arc (t : ℝ) : Circle := Circle.exp (2 * Real.arctan t)

private theorem two_arctan_mem (t : ℝ) : 2 * Real.arctan t ∈ Ioo (-Real.pi) Real.pi := by
  have h := Real.arctan_mem_Ioo t
  constructor <;> linarith [h.1, h.2]

theorem arc_zero : arc 0 = 1 := by simp [arc]

theorem arc_neg (t : ℝ) : arc (-t) = (arc t)⁻¹ := by simp [arc, mul_neg]

theorem isOpenEmbedding_arc : IsOpenEmbedding arc := by
  have h1 : IsOpenEmbedding Real.arctan :=
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding :)
  have h2 : IsOpenEmbedding fun t => 2 * Real.arctan t :=
    ((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenEmbedding.comp h1 :)
  refine .of_continuous_injective_isOpenMap (Circle.exp.continuous.comp h2.continuous)
    (fun s t h => ?_) (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp h2.isOpenMap)
  have hs := two_arctan_mem s
  have ht := two_arctan_mem t
  have := congrArg (fun z : Circle => Complex.arg (z : ℂ)) h
  simp only [arc] at this
  rw [Circle.arg_exp hs.1 hs.2.le, Circle.arg_exp ht.1 ht.2.le] at this
  exact h2.injective this

theorem range_arc : range arc = {Circle.exp Real.pi}ᶜ := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩ h
    have ht := two_arctan_mem t
    have := congrArg (fun w : Circle => Complex.arg (w : ℂ)) (mem_singleton_iff.1 h)
    simp only [arc] at this
    rw [Circle.arg_exp ht.1 ht.2.le, Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at this
    exact ht.2.ne this
  · intro hz
    have h1 := Complex.neg_pi_lt_arg (z : ℂ)
    have h2 : Complex.arg (z : ℂ) < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) fun h =>
      hz (by rw [mem_singleton_iff, ← h, Circle.exp_arg])
    refine ⟨Real.tan (Complex.arg (z : ℂ) / 2), ?_⟩
    rw [arc, Real.arctan_tan (by linarith) (by linarith), mul_div_cancel₀ _ two_ne_zero,
      Circle.exp_arg]

private theorem isPreconnected_univ_prod : IsPreconnected (univ : Set (S2 × ℝ)) := by
  rw [← univ_prod_univ]
  refine IsPreconnected.prod ?_ isPreconnected_univ
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
  exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1

variable {N : OrientedManifold.{u} 3}

/-- The product of the circle and the sphere is decomposed by one sphere into a trivial piece. -/
theorem exists_decomposition_of_circle_prod_sphere (Φ : N.carrier ≃ₜ Circle × S2) :
    ∃ F : Set (Set N.carrier), IsDecomposition F ∧ excess F = 1 ∧
      ∀ Y : OrientedManifold.{u} 3, ¬ Nonempty (Y.carrier ≃ₜ S3) → capCount F Y = 0 := by
  have := N.isTopologicalManifold.t2Space
  let m : Circle ≃ₜ Circle := Homeomorph.mulLeft (Circle.exp Real.pi)
  let c : S2 × ℝ → N.carrier := fun q => Φ.symm (arc q.2, q.1)
  let ψ : S2 × ℝ → N.carrier := fun q => Φ.symm (m (arc q.2), q.1)
  have hc : IsOpenEmbedding c :=
    (Φ.symm.isOpenEmbedding.comp ((isOpenEmbedding_arc.prodMap IsOpenEmbedding.id).comp
      (Homeomorph.prodComm S2 ℝ).isOpenEmbedding) :)
  have hψ : IsOpenEmbedding ψ :=
    (Φ.symm.isOpenEmbedding.comp (((m.isOpenEmbedding.comp isOpenEmbedding_arc).prodMap
      IsOpenEmbedding.id).comp (Homeomorph.prodComm S2 ℝ).isOpenEmbedding) :)
  set S : Set N.carrier := range fun x => c (x, 0) with hSdef
  have hψr : range ψ = Sᶜ := by
    ext z
    constructor
    · rintro ⟨⟨x, t⟩, rfl⟩ ⟨y, hy⟩
      have h := congrArg Prod.fst (Φ.symm.injective hy)
      simp only [arc_zero] at h
      have hmem : arc t ∈ range arc := ⟨t, rfl⟩
      rw [range_arc] at hmem
      refine hmem (m.injective ?_)
      rw [← h]
      simp [m, ← Circle.exp_add, ← two_mul]
    · intro hz
      obtain ⟨⟨w, x⟩, rfl⟩ := Φ.symm.surjective z
      have hw : m.symm w ∈ range arc := by
        rw [range_arc]
        intro h
        refine hz ⟨x, ?_⟩
        have hw1 : w = m (Circle.exp Real.pi) := by
          rw [← mem_singleton_iff.1 h, m.apply_symm_apply]
        simp [c, arc_zero, hw1, m, ← Circle.exp_add, ← two_mul]
      obtain ⟨t, ht⟩ := hw
      exact ⟨(x, t), by simp [ψ, ht]⟩
  have hfam : IsSphereFamily ({S} : Set (Set N.carrier)) :=
    ⟨finite_singleton _, pairwise_singleton _ _, by rintro _ rfl; exact ⟨c, hc, rfl⟩⟩
  have hcut : cut ({S} : Set (Set N.carrier)) = Sᶜ := by rw [cut, sUnion_singleton]
  have hSo : IsOpen (Sᶜ) := hψr ▸ hψ.isOpen_range
  obtain ⟨x₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hcomp : cutComponents ({S} : Set (Set N.carrier)) = {Sᶜ} := by
    refine cutComponents_eq_of_partition (by rintro _ rfl; exact hSo) ?_ ?_
      (pairwise_singleton _ _) (by rw [sUnion_singleton, hcut])
    · rintro _ rfl
      rw [← hψr, ← image_univ]
      exact isPreconnected_univ_prod.image _ hψ.continuous.continuousOn
    · rintro _ rfl
      exact hψr ▸ ⟨_, (x₀, 0), rfl⟩
  have : Nonempty N.carrier := ⟨ψ (x₀, 0)⟩
  have htriv : IsTrivialPiece (Sᶜ : Set N.carrier) := hψr ▸ isTrivialPiece_range hψ
  refine ⟨{S}, ⟨hfam, ?_⟩, ?_, fun Y hY => ?_⟩
  · rw [hcomp]
    rintro _ rfl
    exact .inl htriv
  · simp [excess, hcomp]
  · rw [capCount, hcomp]
    refine (ncard_eq_zero ((finite_singleton _).subset fun P hP => hP.1)).2
      (eq_empty_of_forall_notMem ?_)
    rintro _ ⟨rfl, hc'⟩
    exact hY (hc'.nonempty_homeomorph_of_trivial htriv)

/-- Any two oriented manifolds homeomorphic to the product of the circle and the sphere are
homeomorphic preserving orientations. -/
theorem homeomorphic_of_circle_prod_sphere {N' : OrientedManifold.{u} 3}
    (Φ : N.carrier ≃ₜ Circle × S2) (Φ' : N'.carrier ≃ₜ Circle × S2) : N.Homeomorphic N' := by
  have hN := N.isTopologicalManifold
  have hN' := N'.isTopologicalManifold
  have := hN.t2Space
  have := hN'.t2Space
  have := regularSpace_of_manifold hN'
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)
  have : PreconnectedSpace N.carrier :=
    ⟨Φ.symm.range_coe ▸ isPreconnected_range Φ.symm.continuous⟩
  have : PreconnectedSpace N'.carrier :=
    ⟨Φ'.symm.range_coe ▸ isPreconnected_range Φ'.symm.continuous⟩
  let g : N.carrier ≃ₜ N'.carrier := Φ.trans Φ'.symm
  have hge : IsOpenEmbedding ((univ : Set N.carrier).domRestrict g) :=
    g.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  have hIo := isOpen_manifoldInterior hN
  rcases carries_or_carries_neg (isFamilyOn_localClass N.orientation hN)
    (isFamilyOn_localClass N'.orientation hN') (isPreconnected_manifoldInterior hN)
    (isOpenEmbedding_domRestrict_mono isOpen_univ hge hIo (subset_univ _))
    (fun x hx => (mem_manifoldInterior_iff_of_embedding isOpen_univ hge (mem_univ x)).2 hx)
    with hg | hg
  · exact ⟨g, (preservesOn_iff hN hN' isOpen_univ hge).2 fun x _ hx => hg x hx⟩
  -- the reflection of the product
  let r : N'.carrier ≃ₜ N'.carrier :=
    (Φ'.trans ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl S2))).trans Φ'.symm
  have hre : IsOpenEmbedding ((univ : Set N'.carrier).domRestrict r) :=
    r.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  -- a chart in which it is the reflection of space
  let L : E3 ≃ₜ E2 × ℝ :=
    { toFun := fun v => (!₂[v 1, v 2], v 0)
      invFun := fun q => !₂[q.2, q.1 0, q.1 1]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun q => by
        ext i
        · fin_cases i <;> simp
        · simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨v⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let P := stereographic' 2 v
  have hP : IsOpenEmbedding P.symm := P.symm.isOpenEmbedding (by simp [P])
  let e : Space3.{u} → N'.carrier := fun z =>
    Φ'.symm (arc (L z.down).2, P.symm (L z.down).1)
  have he : IsOpenEmbedding e :=
    (Φ'.symm.isOpenEmbedding.comp ((isOpenEmbedding_arc.prodMap hP).comp
      ((Homeomorph.ulift.trans (L.trans (Homeomorph.prodComm E2 ℝ))).isOpenEmbedding)) :)
  have heI : ∀ z, e z ∈ manifoldInterior 3 N'.carrier := fun z =>
    mem_manifoldInterior_of_chart (he.comp Homeomorph.ulift.symm.isOpenEmbedding) z.down
  have hcomm : r ∘ e = e ∘ liftMap (reflect 3) := by
    funext z
    have h1 : (L (reflect 3 z.down)).1 = (L z.down).1 := by
      ext i
      fin_cases i <;> simp [L, reflect_apply_of_ne]
    have h2 : (L (reflect 3 z.down)).2 = -(L z.down).2 := by simp [L, reflect_apply_zero]
    simp only [comp_apply, r, e, liftMap]
    simp [h1, h2, arc_neg]
  have hrI : ∀ x ∈ manifoldInterior 3 N'.carrier, r x ∈ manifoldInterior 3 N'.carrier := fun x hx =>
    (mem_manifoldInterior_iff_of_embedding isOpen_univ hre (mem_univ x)).2 hx
  rcases carries_or_carries_neg (isFamilyOn_localClass N'.orientation hN')
    (isFamilyOn_localClass N'.orientation hN')
    (isPreconnected_manifoldInterior hN')
    (isOpenEmbedding_domRestrict_mono isOpen_univ hre (isOpen_manifoldInterior hN')
      (subset_univ _)) hrI with hr | hr
  · exfalso
    have hν := isFamilyOn_localClass N'.orientation hN'
    have hee : IsOpenEmbedding ((univ : Set Space3.{u}).domRestrict e) :=
      he.comp isOpen_univ.isOpenEmbedding_subtypeVal
    rcases carries_or_carries_neg isFamilyOn_stdClass hν isPreconnected_univ_space3 hee
      (fun z _ => heI z) with he' | he'
    · have h1 := (he' (ULift.up 0) (mem_univ _)).comp (hr _ (heI _))
      rw [hcomm] at h1
      have h2 := (carries_reflect (ULift.up 0)).comp (he' _ (mem_univ _)).neg
      exact hν.ne_neg (heI (liftMap (reflect 3) (ULift.up 0))) (h1.unique h2)
    · have h1 := (he' (ULift.up 0) (mem_univ _)).comp (hr _ (heI _)).neg
      rw [hcomm] at h1
      have h2 := (carries_reflect (ULift.up 0)).comp (he' _ (mem_univ _)).neg
      rw [neg_neg] at h2
      exact hν.ne_neg (heI (liftMap (reflect 3) (ULift.up 0))) (h1.unique h2).symm
  · refine ⟨g.trans r, (preservesOn_iff hN hN' isOpen_univ
      ((g.trans r).isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).2
      fun x _ hx => ?_⟩
    have := (hg x hx).comp (hr _ ((mem_manifoldInterior_iff_of_embedding isOpen_univ hge
      (mem_univ x)).2 hx)).neg
    rwa [neg_neg] at this

end KneserMilnor
