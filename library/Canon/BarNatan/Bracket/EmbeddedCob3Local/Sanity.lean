/-
Tests for the category of embedded cobordisms modulo the local relations.
-/
import Canon.BarNatan.Bracket.EmbeddedCob3Local
import Canon.BarNatan.EmbeddedSphereRelation.Sanity
import Canon.Lemmas.BarNatan.EmbeddedLocal.Equivalence
import Canon.Lemmas.BarNatan.EmbeddedLocal.JoinedValues

/-!
# Tests for the category `Cob³/l(B)` of embedded cobordisms

The curtain over a smoothing is the identity.  A surface with a closed sphere is zero, and so are a
round sphere and a cap followed by a cup.  A torus is twice the empty surface.  In the curtain over
four arcs a tube may join an arc to the next; the relation `4Tu` holds for these four surfaces, and
it fails if they are paired in another way.  The relations do not collapse the category: a surface
without closed components, for instance an identity, is not a torsion element.  A combination of
surfaces vanishes if and only if that of the underlying abstract cobordisms vanishes in `Cob3l`.
-/

namespace RefinedNotions

namespace EmbeddedCob3l

open CategoryTheory Set Metric BarNatan BarNatan.CylinderCobordism LevelSurface SphereModels
open BarNatan.EmbeddedCob3 hiding of homMk
open RefinedNotions.EmbeddedLocal

variable {B : Set ℂ} {S S' : EmbeddedCob3 B}

/-- A cobordism with boundary `B` as a cobordism with the boundary points `b i`. -/
private theorem isCobordism_of_range_eq {k : ℕ} {b : Fin k → ℂ} (hB : range b = B) {c c' : Set ℂ}
    {C : Set (ℂ × ℝ)} (h : IsCobordism B c' c C) : IsCobordism (range b) c' c C := by
  subst hB
  exact h

/-- The vertical curtain over a smoothing is the identity. -/
theorem homMk_curtain (S : EmbeddedCob3 B) : homMk (EmbeddedCob3.homMk (curtain (curve S))
    (isCobordism_curtain (isSmoothing_curve S)) (isVertical_curtain (curve S))) = 𝟙 (of S) :=
  (congrArg (quotient B).map ((Free.embedding ℤ (EmbeddedCob3 B)).map_id S)).trans
    ((quotient B).map_id _)

/-- A surface with a closed sphere among its components is zero. -/
theorem homMk_eq_zero {C : Set (ℂ × ℝ)} (hC : IsCobordism B (curve S') (curve S) C)
    (hv : IsVertical C) (h : HasSphereComponent C) : homMk (EmbeddedCob3.homMk C hC hv) = 0 :=
  (quotient_map_eq (x' := 0) (Or.inl (AddSubgroup.subset_closure
    ⟨C, hC, hv, h, sub_zero _⟩))).trans ((quotient B).map_zero _ _)

/-- A round sphere is zero. -/
theorem homMk_sphere (S : EmbeddedCob3 ∅)
    (h : IsCobordism ∅ (curve S) (curve S) (surface sphereProfile)) :
    homMk (EmbeddedCob3.homMk _ h exists_collar_sphere) = 0 :=
  homMk_eq_zero h exists_collar_sphere (hasSphereComponent_of_homeomorph
    exists_homeomorph_sphere.1 exists_homeomorph_sphere.2.some)

/-- A cap followed by a cup is zero. -/
theorem homMk_capHom_comp_cupHom : homMk capHom ≫ homMk cupHom = 0 := by
  rw [homMk_comp]
  exact homMk_eq_zero (S := emptyObj) (S' := emptyObj)
    (isCobordism_stack isCobordism_cap isVertical_cap LevelSurface.isCobordism_cup isVertical_cup)
    (isVertical_stack isCobordism_cap.2.2.2.1 LevelSurface.isCobordism_cup.2.2.2.1
      isVertical_cap isVertical_cup)
    (hasSphereComponent_of_homeomorph exists_homeomorph_cap_cup.1
      exists_homeomorph_cap_cup.2.some)

/-- A torus is twice the empty surface. -/
theorem homMk_torus (S : EmbeddedCob3 ∅) (h : IsCobordism ∅ (curve S) (curve S) torus) :
    homMk (EmbeddedCob3.homMk torus h isVertical_torus) = (2 : ℤ) • 𝟙 (of S) := by
  have hS : curve S = ∅ := eq_empty_of_forall_notMem fun z hz =>
    lt_irrefl _ (torus_subset ((h.2.2.2.2.2.1 z).2 hz)).2.1
  obtain ⟨e⟩ := nonempty_homeomorph_torus
  have hp : torus.Nonempty := ⟨_, (e (1, 1)).2⟩
  have hc : connectedComponentIn torus hp.some = torus :=
    isPreconnected_torus.connectedComponentIn hp.some_mem
  have c := AddCircle.homeomorphCircle one_ne_zero
  have h0 : torus \ connectedComponentIn torus hp.some = curtain (curve S) := by
    rw [hc, sdiff_self, hS, curtain, empty_prod]
  have h1 : IsCobordism ∅ (curve S) (curve S) (torus \ connectedComponentIn torus hp.some) := by
    rw [h0]
    exact isCobordism_curtain (isSmoothing_curve S)
  have h2 : IsVertical (torus \ connectedComponentIn torus hp.some) := by
    rw [h0]
    exact isVertical_curtain (curve S)
  have h3 : freeMk (EmbeddedCob3.homMk _ h1 h2) = freeMk (𝟙 S) := by
    simp only [h0]
    rfl
  have key := quotient_map_eq (S := S) (S' := S)
    (x := freeMk (EmbeddedCob3.homMk torus h isVertical_torus)) (x' := (2 : ℤ) • freeMk (𝟙 S))
    (Or.inr (Or.inl (AddSubgroup.subset_closure ⟨torus, hp.some, h, isVertical_torus, h1, h2,
      by rw [hc]; exact torus_subset,
      by rw [hc]; exact ⟨e.symm.trans (c.symm.prodCongr c.symm)⟩, by rw [h3]⟩)))
  rw [Functor.map_zsmul] at key
  exact key.trans (congrArg ((2 : ℤ) • ·) (homMk_curtain S))

/-- The relation `4Tu` for the vertical curtain over four arcs with a tube between neighbours. -/
theorem homMk_joinedHom : homMk (joinedHom 0) + homMk (joinedHom 2) =
    homMk (joinedHom 1) + homMk (joinedHom 3) := by
  obtain ⟨e, he, hin, hout⟩ := exists_joinedArcs_window
  have key := quotient_map_eq (S := fourArcsObj) (S' := fourArcsObj)
    (x := freeMk (joinedHom 0) + freeMk (joinedHom 2))
    (x' := freeMk (joinedHom 1) + freeMk (joinedHom 3))
    (Or.inr (Or.inr (AddSubgroup.subset_closure ⟨fun k => joinedArcs k, e,
      fun k => (isCobordism_joinedArcs k).1, fun k => (isCobordism_joinedArcs k).2,
      ⟨he.contDiff, he.injective, he.bijective_fderiv, he.range_subset⟩, fun k => hin k,
      fun k => hout k, rfl⟩)))
  rwa [Functor.map_add, Functor.map_add] at key

/-- The four surfaces may not be paired in another way. -/
theorem homMk_joinedHom_ne : homMk (joinedHom 0) + homMk (joinedHom 1) ≠
    homMk (joinedHom 2) + homMk (joinedHom 3) := by
  intro h
  obtain ⟨k, b, hb, hB⟩ := exists_strictMono_arg isSmoothing_fourArcs.1 inter_subset_right
  have hS := Underlying.isSmoothing_of_range_eq hB fourArcsObj
  obtain ⟨φ, hφ⟩ := exists_value_joinedArcs hb hS
  set ψ : (of fourArcsObj ⟶ of fourArcsObj) →+ ℤ := φ.comp (forget hb hB).mapAddHom
  have key : ∀ j < 4, ψ (homMk (joinedHom j)) = if j < 2 then 1 else 0 := by
    intro j hj
    obtain ⟨X, hX⟩ := Underlying.exists_isUnderlying hb hS hS
      (isCobordism_of_range_eq hB (isCobordism_joinedArcs j).1)
    exact (congrArg φ (forget_map_homMk hb hB hX)).trans (hφ j hj X hX)
  have h1 := congrArg ψ h
  rw [map_add, map_add, key 0 (by norm_num), key 1 (by norm_num), key 2 (by norm_num),
    key 3 (by norm_num)] at h1
  norm_num at h1

/-- A surface without closed components is not a torsion element. -/
theorem zsmul_homMk_eq_zero_iff {C : Set (ℂ × ℝ)} (hC : IsCobordism B (curve S') (curve S) C)
    (hv : IsVertical C) (h : ∀ p ∈ C, ¬ connectedComponentIn C p ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (n : ℤ) : n • homMk (EmbeddedCob3.homMk C hC hv) = 0 ↔ n = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0, zero_smul]⟩
  obtain ⟨k, b, hb, rfl⟩ := exists_strictMono_arg hC.1.1 (hC.1.2.2.2.2 ▸ inter_subset_right)
  obtain ⟨X, hX⟩ := Underlying.exists_isUnderlying hb (Underlying.isSmoothing_of_range_eq rfl S)
    (Underlying.isSmoothing_of_range_eq rfl S') hC
  have h1 := congrArg (forget hb rfl).map h0
  rw [Functor.map_zsmul, Functor.map_zero, forget_map_homMk hb rfl hX] at h1
  refine (Cob3l.zsmul_homMk_eq_zero_iff ((closed_eq_zero_iff hC hX).2 ?_) n).1 h1
  refine eq_empty_of_forall_notMem fun P hP => ?_
  obtain ⟨⟨p, hp, rfl⟩, hs⟩ := hP
  exact h p hp hs

/-- An identity is not a torsion element. -/
theorem zsmul_id_eq_zero_iff (S : EmbeddedCob3 B) (n : ℤ) : n • 𝟙 (of S) = 0 ↔ n = 0 := by
  rw [← homMk_curtain]
  refine zsmul_homMk_eq_zero_iff (isCobordism_curtain (isSmoothing_curve S))
    (isVertical_curtain _) (fun p hp h => ?_) n
  have hpre : IsPreconnected (({p.1} : Set ℂ) ×ˢ Icc (0 : ℝ) 1) :=
    isPreconnected_singleton.prod isPreconnected_Icc
  have h1 : (p.1, (1 : ℝ)) ∈ connectedComponentIn (curtain (curve S)) p :=
    hpre.subset_connectedComponentIn (show p ∈ ({p.1} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 from ⟨rfl, hp.2⟩)
      (prod_mono (singleton_subset_iff.2 hp.1) subset_rfl) ⟨rfl, zero_le_one, le_rfl⟩
  exact lt_irrefl _ (h h1).2.2

/-- A combination of surfaces vanishes if and only if the same combination of the abstract
cobordisms that underlie them vanishes in `Cob3l`. -/
theorem sum_zsmul_homMk_eq_zero_iff {k : ℕ} {b : Fin k → ℂ} (hb : StrictMono fun i => (b i).arg)
    (hB : range b = B) {ι : Type*} (s : Finset ι) (n : ι → ℤ) (f : ι → (S ⟶ S')) :
    ∑ i ∈ s, n i • homMk (f i) = 0 ↔
      ∑ i ∈ s, n i • Cob3l.homMk (Cob3.cob ((Underlying.forget hb hB).map (f i))) = 0 := by
  rw [← map_eq_zero_iff (forget hb hB).mapAddHom (bijective_forget_map hb hB S S').1, map_sum]
  refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
  exact (map_zsmul _ _ _).trans (congrArg _ (forget_map_homMk' hb hB (f i)))

end EmbeddedCob3l

end RefinedNotions
