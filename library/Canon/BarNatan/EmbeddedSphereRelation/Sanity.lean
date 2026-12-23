import Canon.BarNatan.EmbeddedSphereRelation
import Canon.BarNatan.EmbeddedCob3.Sanity
import Canon.Lemmas.BarNatan.CylinderSphereModels
import Canon.Lemmas.BarNatan.SphereComponent

/-!
# Tests for the relation `S` on embedded cobordisms

A cobordism is related to zero exactly when it has a closed sphere, and this does not depend on
the surface that is chosen in its isotopy class; a component that is a sphere cannot reach the
boundary of the cylinder.  A round sphere, the cap followed by the cup, and the curtain over the
diameter beside a sphere are related to zero, as is a torus placed under a sphere; a torus, an
identity and the two discs of the cup followed by the cap are not.  Two formal combinations are
related exactly when their coefficients agree at every class without a closed sphere, and the
relation is an equivalence compatible with sums and with composition on both sides.
-/

namespace BarNatan

namespace EmbeddedCob3

open Set Metric CategoryTheory CylinderCobordism LevelSurface CylinderModels SphereModels

variable {B : Set ℂ} {S S' T T' : EmbeddedCob3 B}

/-! ### The generators -/

/-- The classes that have a representative with a sphere component: here every representative
has one. -/
theorem exists_hasSphereComponent_iff {C : Set (ℂ × ℝ)}
    (hC : IsCobordism B (curve S') (curve S) C) (hv : IsVertical C) :
    (∃ (C' : Set (ℂ × ℝ)) (hC' : IsCobordism B (curve S') (curve S) C') (hv' : IsVertical C'),
      HasSphereComponent C' ∧ homMk C' hC' hv' = homMk C hC hv) ↔ HasSphereComponent C := by
  refine ⟨fun h => ?_, fun h => ⟨C, hC, hv, h, rfl⟩⟩
  obtain ⟨C', hC', hv', h, he⟩ := h
  exact h.of_boundaryIsotopic ((homMk_eq_homMk_iff hC' hv' hC hv).1 he) hC'.2.2.2.1

/-- Two formal combinations are related by `S` exactly when they have the same coefficient at
every cobordism without a closed sphere. -/
theorem sphereRel_iff (f g : freeOf S ⟶ freeOf S') :
    sphereRel f g ↔ ∀ (C : Set (ℂ × ℝ)) (hC : IsCobordism B (curve S') (curve S) C)
      (hv : IsVertical C), ¬ HasSphereComponent C →
        coeff f (homMk C hC hv) = coeff g (homMk C hC hv) := by
  rw [sphereRel, mem_closure_freeMk_iff (fun φ => ∃ (C : Set (ℂ × ℝ))
    (hC : IsCobordism B (curve S') (curve S) C) (hv : IsVertical C),
      HasSphereComponent C ∧ homMk C hC hv = φ)]
  · constructor
    · intro h C hC hv hn
      have := h (homMk C hC hv) (mt (exists_hasSphereComponent_iff hC hv).1 hn)
      rwa [coeff_sub, sub_eq_zero] at this
    · intro h φ hφ
      obtain ⟨C, hC, hv, rfl, -⟩ := exists_homMk_eq φ
      rw [coeff_sub, sub_eq_zero]
      exact h C hC hv (mt (exists_hasSphereComponent_iff hC hv).2 hφ)
  · intro y
    constructor
    · rintro ⟨C, hC, hv, h, rfl⟩
      exact ⟨_, ⟨C, hC, hv, h, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨C, hC, hv, h, rfl⟩, rfl⟩
      exact ⟨C, hC, hv, h, rfl⟩

/-- A cobordism is related to zero by `S` exactly when it has a closed sphere among its
components. -/
theorem sphereRel_freeMk_zero_iff {C : Set (ℂ × ℝ)}
    (hC : IsCobordism B (curve S') (curve S) C) (hv : IsVertical C) :
    sphereRel (freeMk (homMk C hC hv)) 0 ↔ HasSphereComponent C := by
  classical
  rw [sphereRel_iff]
  constructor
  · intro h
    by_contra hn
    have := h C hC hv hn
    rw [coeff_freeMk, coeff_zero, if_pos rfl] at this
    exact one_ne_zero this
  · intro h D hD hvD hn
    rw [coeff_freeMk, coeff_zero, if_neg]
    intro he
    exact hn (h.of_boundaryIsotopic ((homMk_eq_homMk_iff hC hv hD hvD).1 he) hC.2.2.2.1)

/-- In a cobordism, a component homeomorphic to the two-sphere has empty boundary: it misses
the two discs and the wall. -/
theorem hasSphereComponent_iff_homeomorph {T₀ T₁ : Set ℂ} {C : Set (ℂ × ℝ)}
    (hC : IsCobordism B T₀ T₁ C) :
    HasSphereComponent C ↔ ∃ p ∈ C,
      Nonempty (connectedComponentIn C p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun ⟨p, hp, _, he⟩ => ⟨p, hp, he⟩, fun ⟨p, hp, ⟨e⟩⟩ =>
    ⟨p, hp, subset_interior_of_homeomorph_sphere hC.2.2.2.2.1 hC.2.2.2.1
      (connectedComponentIn_subset C p) e, ⟨e⟩⟩⟩

/-! ### The relation -/

/-- The relation `S` is an equivalence relation. -/
theorem sphereRel_equivalence : Equivalence (sphereRel (S := S) (S' := S')) where
  refl f := (sphereRel_iff f f).2 fun _ _ _ _ => rfl
  symm h := (sphereRel_iff _ _).2 fun C hC hv hn => ((sphereRel_iff _ _).1 h C hC hv hn).symm
  trans h h' := (sphereRel_iff _ _).2 fun C hC hv hn =>
    ((sphereRel_iff _ _).1 h C hC hv hn).trans ((sphereRel_iff _ _).1 h' C hC hv hn)

/-- The relation `S` is compatible with sums. -/
theorem sphereRel_add {f₁ f₂ g₁ g₂ : freeOf S ⟶ freeOf S'} (hf : sphereRel f₁ f₂)
    (hg : sphereRel g₁ g₂) : sphereRel (f₁ + g₁) (f₂ + g₂) := by
  have h := add_mem hf hg
  rwa [sub_add_sub_comm] at h

/-- The relation `S` is local: it is compatible with composition on both sides. -/
theorem sphereRel_comp (a : freeOf T ⟶ freeOf S) (b : freeOf S' ⟶ freeOf T')
    {f g : freeOf S ⟶ freeOf S'} (h : sphereRel f g) :
    sphereRel (a ≫ f ≫ b) (a ≫ g ≫ b) := by
  unfold sphereRel at h ⊢
  rw [← Preadditive.comp_sub, ← Preadditive.sub_comp]
  refine comp_mem_closure ?_ a b h
  rintro φ ψ y ⟨C, hC, hv, hs, rfl⟩
  obtain ⟨A, hA, hAv, rfl, -⟩ := exists_homMk_eq φ
  obtain ⟨D, hD, hDv, rfl, -⟩ := exists_homMk_eq ψ
  have hCD := isCobordism_stack hC hv hD hDv
  have hCDv := isVertical_stack hC.2.2.2.1 hD.2.2.2.1 hv hDv
  refine AddSubgroup.subset_closure ⟨stack A (stack C D),
    isCobordism_stack hA hAv hCD hCDv,
    isVertical_stack hA.2.2.2.1 hCD.2.2.2.1 hAv hCDv,
    (hs.stack_left hC.2.2.1 hD.2.2.1 hD.2.2.2.1).stack_right hCD.2.2.1 hA.2.2.1 hA.2.2.2.1, ?_⟩
  exact (congrArg (freeMk (homMk A hA hAv) ≫ ·)
    ((Free.embedding ℤ (EmbeddedCob3 B)).map_comp _ _).symm).trans
      ((Free.embedding ℤ (EmbeddedCob3 B)).map_comp _ _).symm

/-! ### Examples -/

/-- A composite of two cobordisms, as a formal combination. -/
theorem freeMk_comp {U : EmbeddedCob3 B} (f : S ⟶ T) (g : T ⟶ U) :
    freeMk f ≫ freeMk g = freeMk (f ≫ g) :=
  ((Free.embedding ℤ (EmbeddedCob3 B)).map_comp f g).symm

/-- The round sphere is related to zero. -/
theorem sphereRel_sphereHom : sphereRel (freeMk sphereHom) 0 :=
  (sphereRel_freeMk_zero_iff (S := emptyObj) (S' := emptyObj) isCobordism_sphere
    isVertical_sphere).2
    (hasSphereComponent_of_homeomorph exists_homeomorph_sphere.1
      exists_homeomorph_sphere.2.some)

/-- The cap followed by the cup, a closed sphere, is related to zero. -/
theorem sphereRel_capHom_cupHom : sphereRel (freeMk capHom ≫ freeMk cupHom) 0 := by
  rw [freeMk_comp]
  exact (sphereRel_freeMk_zero_iff (S := emptyObj) (S' := emptyObj)
    (isCobordism_stack isCobordism_cap isVertical_cap LevelSurface.isCobordism_cup isVertical_cup)
    (isVertical_stack isCobordism_cap.2.2.2.1 LevelSurface.isCobordism_cup.2.2.2.1
      isVertical_cap isVertical_cup)).2
    (hasSphereComponent_of_homeomorph exists_homeomorph_cap_cup.1
      exists_homeomorph_cap_cup.2.some)

/-- The curtain over the diameter together with a sphere beside it is related to zero. -/
theorem sphereRel_curtain_union_sphere :
    sphereRel (freeMk (homMk (S := arcObj) (S' := arcObj)
      ({q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0} ∪
        {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16})
      isCobordism_curtain_union_roundSphere
      ((curtain_diameter ▸ isVertical_curtain _).union isVertical_roundSphere))) 0 := by
  refine (sphereRel_freeMk_zero_iff (S := arcObj) (S' := arcObj) _ _).2 ?_
  rw [union_comm]
  have hsub := exists_homeomorph_roundSphere.1
  refine (hasSphereComponent_of_homeomorph hsub exists_homeomorph_roundSphere.2.some).union
    (((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const)
      fun q hq => ⟨ball_subset_closedBall (hsub hq).1, Ioo_subset_Icc_self (hsub hq).2⟩)
    CylinderCobordism.isCobordism_curtain.2.2.1.isClosed ?_
  rw [disjoint_left]
  rintro q hq ⟨-, him⟩
  have h1 := (lt_of_sqDist_le (le_of_eq hq)).2.2.2
  rw [him] at h1
  linarith

/-- A torus with a sphere above it, a cobordism of degree zero with a closed sphere among its
components, is related to zero. -/
theorem sphereRel_sphere_torus (S : EmbeddedCob3 ∅)
    (hs : IsCobordism ∅ (curve S) (curve S) (surface sphereProfile))
    (ht : IsCobordism ∅ (curve S) (curve S) torus) :
    sphereRel (freeMk (homMk _ hs exists_collar_sphere ≫ homMk torus ht isVertical_torus)) 0 :=
  (sphereRel_freeMk_zero_iff (isCobordism_stack hs exists_collar_sphere ht isVertical_torus)
    (isVertical_stack hs.2.2.2.1 ht.2.2.2.1 exists_collar_sphere isVertical_torus)).2
    ((hasSphereComponent_of_homeomorph exists_homeomorph_sphere.1
      exists_homeomorph_sphere.2.some).stack_left hs.2.2.1 ht.2.2.1 ht.2.2.2.1)

/-- A torus alone has no closed sphere. -/
theorem not_hasSphereComponent_torus : ¬ HasSphereComponent torus := by
  rintro ⟨p, hp, -, ⟨e⟩⟩
  exact isEmpty_homeomorph_torus_sphere.false
    ((Homeomorph.setCongr (isPreconnected_torus.connectedComponentIn hp).symm).trans e)

/-- The torus is a morphism from the empty smoothing to itself. -/
theorem isCobordism_torus_emptyObj :
    IsCobordism ∅ (curve emptyObj) (curve emptyObj) torus :=
  isCobordism_torus

/-- A torus is not related to zero. -/
theorem not_sphereRel_torus (S : EmbeddedCob3 ∅)
    (ht : IsCobordism ∅ (curve S) (curve S) torus) :
    ¬ sphereRel (freeMk (homMk torus ht isVertical_torus)) 0 := fun h =>
  not_hasSphereComponent_torus ((sphereRel_freeMk_zero_iff ht isVertical_torus).1 h)

/-- A curtain has no closed sphere: each component reaches the top disc. -/
theorem not_hasSphereComponent_curtain (A : Set ℂ) : ¬ HasSphereComponent (curtain A) := by
  rintro ⟨p, hp, hint, -⟩
  have hpre : IsPreconnected (({p.1} : Set ℂ) ×ˢ Icc (0 : ℝ) 1) :=
    isPreconnected_singleton.prod isPreconnected_Icc
  have h : (p.1, (1 : ℝ)) ∈ connectedComponentIn (curtain A) p :=
    hpre.subset_connectedComponentIn (show p ∈ ({p.1} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 from ⟨rfl, hp.2⟩)
      (prod_mono (singleton_subset_iff.2 hp.1) subset_rfl) ⟨rfl, zero_le_one, le_rfl⟩
  exact lt_irrefl _ (hint h).2.2

/-- No identity is related to zero. -/
theorem not_sphereRel_id (S : EmbeddedCob3 B) : ¬ sphereRel (𝟙 (freeOf S)) 0 := by
  intro h
  have h' : sphereRel (freeMk (𝟙 S)) 0 := by
    rwa [show freeMk (𝟙 S) = 𝟙 (freeOf S) from (Free.embedding ℤ (EmbeddedCob3 B)).map_id S]
  exact not_hasSphereComponent_curtain _ ((sphereRel_freeMk_zero_iff
    (isCobordism_curtain (isSmoothing_curve S)) (isVertical_curtain _)).1 h')

/-- Twice an identity is not related to zero. -/
theorem not_sphereRel_id_add_id (S : EmbeddedCob3 B) :
    ¬ sphereRel (𝟙 (freeOf S) + 𝟙 (freeOf S)) 0 := by
  classical
  intro h
  have h1 := (sphereRel_iff _ _).1 h (curtain (curve S))
    (isCobordism_curtain (isSmoothing_curve S)) (isVertical_curtain _)
    (not_hasSphereComponent_curtain _)
  rw [← (show freeMk (𝟙 S) = 𝟙 (freeOf S) from (Free.embedding ℤ (EmbeddedCob3 B)).map_id S),
    coeff_zero] at h1
  change coeff (freeMk (𝟙 S)) (𝟙 S) + coeff (freeMk (𝟙 S)) (𝟙 S) = 0 at h1
  rw [coeff_freeMk, if_pos rfl] at h1
  norm_num at h1

end EmbeddedCob3

end BarNatan
