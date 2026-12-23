import Canon.BarNatan.SphereRelation
import Canon.BarNatan.Cob3.Sanity
import Canon.BarNatan.EmbeddedSphereRelation.Sanity
import Canon.Lemmas.BarNatan.FreeSpan
import Canon.Lemmas.BarNatan.Underlying.ClosedSphere

/-!
# Tests for the relation `S`

The relation `S` sets a cobordism to zero exactly when it has a closed sphere: a cup followed by
a cap, a sphere beside a surface of genus two and a sphere beside a torus are related to zero,
while a torus, twice the empty cobordism and the identity of a smoothing are not.  Two formal
combinations are related exactly when they have the same coefficient at every cobordism without
closed sphere, so that these cobordisms form a basis of the quotient.  The relation is an
equivalence relation compatible with sums and with composition on both sides, it is contained in
the local relations that define `Cob3l k`, where related combinations become equal, and
Khovanov's matrices do not tell related combinations apart.  The relation `T` is not a
consequence of `S`: a torus is not related to twice the empty cobordism.

For surfaces in the cylinder the relation is that of Section 3 of the source: such a surface has a
closed sphere among its components exactly when the cobordism that underlies it is related to zero.
-/

namespace BarNatan

namespace SphereRelationSanity

open CategoryTheory Cob3Sanity

variable {k : ℕ} {O O' P P' : Smoothing k}

/-- The relation `S` declares a cobordism with a closed sphere equal to zero. -/
theorem sphereRel_freeMk_zero (C : Cobordism O O') (h : 0 ∈ C.closed) :
    sphereRel (Cob3.freeMk C) 0 := by
  unfold sphereRel
  rw [sub_zero]
  exact AddSubgroup.subset_closure ⟨C, h, rfl⟩

/-- Two formal combinations of cobordisms are related by `S` exactly when they have the same
coefficient at every cobordism without closed sphere. -/
theorem sphereRel_iff (f g : Cob3.freeOf O ⟶ Cob3.freeOf O') :
    sphereRel f g ↔ ∀ C : Cobordism O O', 0 ∉ C.closed → Cob3.coeff f C = Cob3.coeff g C := by
  unfold sphereRel
  rw [Cob3.mem_closure_freeMk_iff (fun C : Cobordism O O' => 0 ∈ C.closed)]
  exact forall₂_congr fun C _ => by rw [Cob3.coeff_sub, sub_eq_zero]

/-- A cobordism is related to zero by `S` only if it has a closed sphere. -/
theorem sphereRel_freeMk_zero_iff (C : Cobordism O O') :
    sphereRel (Cob3.freeMk C) 0 ↔ 0 ∈ C.closed := by
  refine ⟨fun h => ?_, sphereRel_freeMk_zero C⟩
  by_contra hC
  have h1 := (sphereRel_iff _ _).1 h C hC
  rw [Cob3.coeff_freeMk_self, Cob3.coeff_zero] at h1
  exact one_ne_zero h1

/-- Two cobordisms are related by `S` exactly when they are equal or both have a closed
sphere. -/
theorem sphereRel_freeMk_iff (C D : Cobordism O O') :
    sphereRel (Cob3.freeMk C) (Cob3.freeMk D) ↔ C = D ∨ (0 ∈ C.closed ∧ 0 ∈ D.closed) := by
  rw [sphereRel_iff]
  constructor
  · intro h
    by_cases hCD : C = D
    · exact Or.inl hCD
    · refine Or.inr ⟨?_, ?_⟩
      · by_contra hC
        have h1 := h C hC
        rw [Cob3.coeff_freeMk_self, Cob3.coeff_freeMk_of_ne (Ne.symm hCD)] at h1
        exact one_ne_zero h1
      · by_contra hD
        have h1 := h D hD
        rw [Cob3.coeff_freeMk_self, Cob3.coeff_freeMk_of_ne hCD] at h1
        exact zero_ne_one h1
  · rintro (rfl | ⟨hC, hD⟩) E hE
    · rfl
    · rw [Cob3.coeff_freeMk_of_ne (C := C) (D := E) fun h => hE (h ▸ hC),
        Cob3.coeff_freeMk_of_ne (C := D) (D := E) fun h => hE (h ▸ hD)]

/-- The relation `S` is an equivalence relation. -/
theorem sphereRel_equivalence : Equivalence (sphereRel (O := O) (O' := O')) where
  refl f := (sphereRel_iff f f).2 fun _ _ => rfl
  symm h := (sphereRel_iff _ _).2 fun C hC => ((sphereRel_iff _ _).1 h C hC).symm
  trans h h' := (sphereRel_iff _ _).2 fun C hC =>
    ((sphereRel_iff _ _).1 h C hC).trans ((sphereRel_iff _ _).1 h' C hC)

/-- The relation `S` is compatible with sums. -/
theorem sphereRel_add {f₁ f₂ g₁ g₂ : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hf : sphereRel f₁ f₂)
    (hg : sphereRel g₁ g₂) : sphereRel (f₁ + g₁) (f₂ + g₂) := by
  have h := add_mem hf hg
  rwa [sub_add_sub_comm] at h

/-- A cobordism placed below and a cobordism placed atop a cobordism with a closed sphere give
a cobordism with a closed sphere. -/
theorem zero_mem_closed_comp (A : Cobordism P O) (C : Cobordism O O') (B : Cobordism O' P')
    (h : 0 ∈ C.closed) : 0 ∈ (A.comp (C.comp B)).closed :=
  Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inr
    (Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inl h)))))))

/-- The relation `S` is local: it is compatible with composition on both sides. -/
theorem sphereRel_comp (a : Cob3.freeOf P ⟶ Cob3.freeOf O) (b : Cob3.freeOf O' ⟶ Cob3.freeOf P')
    {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'} (h : sphereRel f g) :
    sphereRel (a ≫ f ≫ b) (a ≫ g ≫ b) := by
  unfold sphereRel at h ⊢
  rw [← Preadditive.comp_sub, ← Preadditive.sub_comp]
  refine Cob3.comp_mem_closure ?_ a b h
  rintro A B y ⟨C, hC, rfl⟩
  refine AddSubgroup.subset_closure ⟨A.comp (C.comp B), zero_mem_closed_comp A C B hC, ?_⟩
  exact (congrArg (Cob3.freeMk A ≫ ·) ((Free.embedding ℤ (Cob3 k)).map_comp _ _).symm).trans
    ((Free.embedding ℤ (Cob3 k)).map_comp _ _).symm

/-- The relation `S` is one of the local relations by which `Cob3l k` is the quotient. -/
theorem localRel_of_sphereRel {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'} (h : sphereRel f g) :
    localRel k f g := by
  refine AddSubgroup.closure_mono ?_ h
  rintro x ⟨C, hC, rfl⟩
  refine ⟨O, O', 𝟙 _, Cob3.freeMk C, 𝟙 _, Or.inl ⟨C, hC, rfl⟩, ?_⟩
  rw [Category.comp_id, Category.id_comp]

/-- Formal combinations related by `S` become equal in `Cob3l k`. -/
theorem quotient_map_eq_of_sphereRel {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (h : sphereRel f g) : (Cob3l.quotient k).map f = (Cob3l.quotient k).map g :=
  CategoryTheory.Quotient.sound (localRel k) (localRel_of_sphereRel h)

/-- Khovanov's topological field theory satisfies the relation `S`: formal combinations related
by `S` have the same matrix. -/
theorem khovanov_eq_of_sphereRel {O O' : Smoothing 0} {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (h : sphereRel f g) : khovanov O O' f = khovanov O O' g :=
  khovanov_eq_of_localRel f g (localRel_of_sphereRel h)

/-- A cup followed by a cap, a closed sphere, is related to zero. -/
theorem sphereRel_cup_cap : sphereRel (Cob3.freeMk cup ≫ Cob3.freeMk cap) 0 := by
  have h : Cob3.freeMk cup ≫ Cob3.freeMk cap = Cob3.freeMk (closedSurface 0) :=
    ((Free.embedding ℤ (Cob3 0)).map_comp _ _).symm.trans
      (congrArg (Free.embedding ℤ (Cob3 0)).map cup_comp_cap)
  rw [h]
  exact sphereRel_freeMk_zero _ (by decide)

/-- A sphere beside a closed surface of genus two is related to zero. -/
theorem sphereRel_sphere_genus_two :
    sphereRel (Cob3.freeMk ((closedSurface 2).addClosed 0)) 0 :=
  sphereRel_freeMk_zero _ (by decide)

/-- A closed torus is not related to zero. -/
theorem not_sphereRel_torus : ¬ sphereRel (Cob3.freeMk (closedSurface 1)) 0 := fun h =>
  absurd ((sphereRel_freeMk_zero_iff _).1 h) (by decide)

/-- The identity of a smoothing is not related to zero. -/
theorem not_sphereRel_id (O : Smoothing k) : ¬ sphereRel (𝟙 (Cob3.freeOf O)) 0 := fun h =>
  absurd ((sphereRel_freeMk_zero_iff (Cobordism.id O)).1 h) (Multiset.notMem_zero 0)

/-- The relation `T` does not follow from `S`: a closed torus is not related to twice the empty
cobordism, although the two are equal in `Cob3l 0`. -/
theorem not_sphereRel_torus_two :
    ¬ sphereRel (Cob3.freeMk (closedSurface 1)) (2 • 𝟙 (Cob3.freeOf (loops 0))) ∧
      (Cob3l.quotient 0).map (Cob3.freeMk (closedSurface 1)) =
        (Cob3l.quotient 0).map (2 • 𝟙 (Cob3.freeOf (loops 0))) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := (sphereRel_iff _ _).1 h (closedSurface 1) (by decide)
    rw [Cob3.coeff_freeMk_self] at h1
    have h2 : Cob3.coeff (2 • 𝟙 (Cob3.freeOf (loops 0))) (closedSurface 1) = 0 := by
      change (2 : ℕ) • Cob3.coeff (Cob3.freeMk (Cobordism.id (loops 0))) (closedSurface 1) = 0
      rw [Cob3.coeff_freeMk_of_ne (by decide), smul_zero]
    rw [h2] at h1
    exact one_ne_zero h1
  · rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    exact torus_eq_two

/-! ### Surfaces in the cylinder -/

open Set CylinderCobordism in
/-- **The relation `S` of the cobordisms in the cylinder**: a surface `C` in the cylinder is related
to zero there, that is a component of `C` without boundary is homeomorphic to the two-sphere,
exactly when the cobordism that underlies `C` is related to zero. -/
theorem sphereRel_forget_iff {b : Fin k → ℂ} (hb : StrictMono fun i => (b i).arg)
    {S S' : EmbeddedCob3 (range b)} {C : Set (ℂ × ℝ)}
    (hC : IsCobordism (range b) (EmbeddedCob3.curve S') (EmbeddedCob3.curve S) C)
    (hv : EmbeddedCob3.IsVertical C)
    {X : Cobordism (Cob3.smoothing ((forget hb).obj S)) (Cob3.smoothing ((forget hb).obj S'))}
    (hX : (forget hb).map (EmbeddedCob3.homMk C hC hv) = Cob3.homMk X) :
    sphereRel (Cob3.freeMk X) 0 ↔
      EmbeddedCob3.sphereRel (EmbeddedCob3.freeMk (EmbeddedCob3.homMk C hC hv)) 0 :=
  (sphereRel_freeMk_zero_iff X).trans
    ((((Underlying.forget_map_homMk_eq_iff hb rfl).1 hX).zero_mem_closed_iff hC).trans
      (EmbeddedCob3.sphereRel_freeMk_zero_iff hC hv).symm)

end SphereRelationSanity

end BarNatan
