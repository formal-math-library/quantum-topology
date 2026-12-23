import Canon.Algebra.Homology.SpectralSequence.Filtered.Functoriality
import Canon.Algebra.Homology.SpectralSequence.Filtered
import Canon.Algebra.Homology.SpectralSequence.Filtered.Basic.Sanity

/-!
# Tests for maps of filtered chain complexes

A map of filtered chain complexes is a chain map with a property, the maps compose as chain maps
do, and the induced maps `E⁰_pA ⟶ E⁰_pB` are those of the quotients: they commute with the
quotient maps, respect identities and composites, and vanish on maps that lower the filtration.

Examples: every chain map preserves the filtrations by degree, and there the induced map on
`E⁰_p` in degree `p` is the chain map itself; the identity of a complex is a map from a finer
filtration to a coarser one and not the other way; the identity from the one-step filtration
moved up by one to itself is a non-zero map that induces zero on every `E⁰_p`.
-/

namespace ChainComplex.Filtration.FunctorialitySanity

open CategoryTheory ChainComplex.Filtration.Sanity

universe u

/-- Every chain map preserves the filtrations by degree. -/
def byDegreeHom {R : Type u} [Ring R] {A B : ChainComplex (ModuleCat.{u} R) ℤ} (f : A ⟶ B) :
    Hom (byDegree A) (byDegree B) where
  toHom := f
  map_piece p n x hx := by
    by_cases h : n ≤ p
    · rw [byDegree_piece_of_le B h]
      exact Submodule.mem_top
    · rw [byDegree_piece_of_lt A (not_le.1 h)] at hx
      rw [(Submodule.mem_bot R).1 hx, map_zero]
      exact zero_mem _

/-- The filtration `F` moved up by `s`: its `p`-th term is `F_{p-s}A`. -/
def shift {R : Type u} [Ring R] {A : ChainComplex (ModuleCat.{u} R) ℤ} (F : A.Filtration)
    (s : ℤ) : A.Filtration where
  piece p n := F.piece (p - s) n
  mono _ _ h n := F.mono (sub_le_sub_right h s) n
  map_d p i j := F.map_d (p - s) i j

/-- The identity of `A`, as a map from a filtration of `A` to one with larger terms. -/
def ofLE {R : Type u} [Ring R] {A : ChainComplex (ModuleCat.{u} R) ℤ} {F G : A.Filtration}
    (h : ∀ p n, F.piece p n ≤ G.piece p n) : Hom F G where
  toHom := 𝟙 A
  map_piece p n _ hx := h p n hx

section General

variable {R : Type u} [Ring R] {A B C D : ChainComplex (ModuleCat.{u} R) ℤ}
  {F : A.Filtration} {G : B.Filtration} {H : C.Filtration} {K : D.Filtration}

/-- A map of filtered chain complexes is a chain map with a property: it is determined by its
chain map. -/
theorem toHom_injective : Function.Injective (Hom.toHom : Hom F G → (A ⟶ B)) :=
  fun _ _ h => Hom.ext h

/-- The chain maps of the maps of filtered complexes are the chain maps that carry each `F_pA`
into `G_pB`. -/
theorem exists_toHom_eq_iff (f : A ⟶ B) :
    (∃ φ : Hom F G, φ.toHom = f) ↔ ∀ p n, (F.piece p n).map (f.f n).hom ≤ G.piece p n := by
  constructor
  · rintro ⟨φ, rfl⟩ p n _ ⟨x, hx, rfl⟩
    exact φ.map_piece p n x hx
  · intro h
    exact ⟨⟨f, fun p n x hx => h p n (Submodule.mem_map_of_mem hx)⟩, rfl⟩

/-- The restriction `F_pA ⟶ G_pB` of a map of filtered complexes is the restriction of its chain
map: it commutes with the inclusions into `A` and `B`. -/
theorem subcomplexMap_ι (φ : Hom F G) (p : ℤ) :
    φ.subcomplexMap p ≫ G.ι p = F.ι p ≫ φ.toHom :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The restrictions of a map of filtered chain complexes commute with the inclusions
`F_pA ⊆ F_qA` and `G_pB ⊆ G_qB` for `p ≤ q`. -/
theorem incl_subcomplexMap (φ : Hom F G) {p q : ℤ} (h : p ≤ q) :
    F.incl h ≫ φ.subcomplexMap q = φ.subcomplexMap p ≫ G.incl h :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The induced map on associated graded complexes is the map of the quotients: it commutes with
the quotient maps `F_pA → E⁰_pA` and `G_pB → E⁰_pB`. -/
theorem π_grMap (φ : Hom F G) (p : ℤ) : F.π p ≫ φ.grMap p = φ.subcomplexMap p ≫ G.π p :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The induced map `E⁰_pA ⟶ E⁰_pB` sends the class of `x ∈ (F_pA)_n` to the class of its
image. -/
theorem grMap_mk (φ : Hom F G) (p n : ℤ) (x : F.piece p n) :
    ((φ.grMap p).f n).hom (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk ⟨(φ.toHom.f n).hom x, φ.map_piece p n x x.2⟩ : (G.gr p).X n) :=
  rfl

/-- The identity is a left unit for the composition. -/
theorem id_comp (φ : Hom F G) : (Hom.id F).comp φ = φ :=
  Hom.ext (Category.id_comp _)

/-- The identity is a right unit for the composition. -/
theorem comp_id (φ : Hom F G) : φ.comp (Hom.id G) = φ :=
  Hom.ext (Category.comp_id _)

/-- The composition is associative. -/
theorem comp_assoc (φ : Hom F G) (ψ : Hom G H) (χ : Hom H K) :
    (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) :=
  Hom.ext (Category.assoc _ _ _)

/-- The composite `φ.comp ψ` applies `φ` first: on elements it is `x ↦ ψ (φ x)`. -/
theorem comp_apply (φ : Hom F G) (ψ : Hom G H) (n : ℤ) (x : A.X n) :
    ((φ.comp ψ).toHom.f n).hom x = (ψ.toHom.f n).hom ((φ.toHom.f n).hom x) :=
  rfl

/-- A composite with the zero map on the left is the zero map. -/
theorem zero_comp (ψ : Hom G H) : (0 : Hom F G).comp ψ = (0 : Hom F H) :=
  Hom.ext Limits.zero_comp

/-- A composite with the zero map on the right is the zero map. -/
theorem comp_zero (φ : Hom F G) : φ.comp (0 : Hom G H) = (0 : Hom F H) :=
  Hom.ext Limits.comp_zero

/-- The zero maps are the only maps of filtered complexes that absorb every composite: if a
family `z` of maps between all pairs of filtered complexes has `φ.comp (z G H) = z F H` for
every `φ`, then each `z F G` is the zero map. -/
theorem eq_zero_of_forall_comp_eq
    (z : ∀ {A B : ChainComplex (ModuleCat.{u} R) ℤ} (F : A.Filtration) (G : B.Filtration),
      Hom F G)
    (hz : ∀ {A B C : ChainComplex (ModuleCat.{u} R) ℤ} {F : A.Filtration} {G : B.Filtration}
      {H : C.Filtration} (φ : Hom F G), φ.comp (z G H) = z F H) :
    z F G = (0 : Hom F G) :=
  (hz (0 : Hom F F)).symm.trans (zero_comp (z F G))

/-- The zero map of a filtered complex to itself is the identity exactly when the complex is
zero. -/
theorem zero_eq_id_iff : (0 : Hom F F) = Hom.id F ↔ ∀ n, Subsingleton (A.X n) := by
  constructor
  · intro h n
    refine ⟨fun x y => ?_⟩
    have key (z : A.X n) : z = 0 :=
      (congrArg (fun φ : Hom F F => (φ.toHom.f n).hom z) h).symm
    rw [key x, key y]
  · intro h
    exact Hom.ext (HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
      (LinearMap.ext fun x => (h n).elim _ _))

/-- The identity induces the identity of `E⁰_pA`. -/
theorem grMap_id (p : ℤ) : (Hom.id F).grMap p = 𝟙 (F.gr p) :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))

/-- The map induced by a composite is the composite of the induced maps: `E⁰_p` is a functor. -/
theorem grMap_comp (φ : Hom F G) (ψ : Hom G H) (p : ℤ) :
    (φ.comp ψ).grMap p = φ.grMap p ≫ ψ.grMap p :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))

/-- The zero map induces the zero map of `E⁰_p`. -/
theorem grMap_zero (p : ℤ) : (0 : Hom F G).grMap p = 0 :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (LinearMap.ext fun _ =>
      (Submodule.Quotient.mk_eq_zero _).2 (show (0 : B.X n) ∈ G.piece (p - 1) n from zero_mem _)))

/-- A map of filtered complexes that carries `F_pA` into `G_{p-1}B` induces the zero map
`E⁰_pA ⟶ E⁰_pB`. -/
theorem grMap_eq_zero_of_forall_mem (φ : Hom F G) (p : ℤ)
    (h : ∀ n, ∀ x ∈ F.piece p n, (φ.toHom.f n).hom x ∈ G.piece (p - 1) n) : φ.grMap p = 0 :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
      (Submodule.Quotient.mk_eq_zero _).2 (h n x.1 x.2)))

/-- The identity of `A` is a map of filtered complexes from `F` to `F'` exactly when every
`F_pA` lies in `F'_pA`. -/
theorem exists_toHom_eq_id_iff {F' : A.Filtration} :
    (∃ φ : Hom F F', φ.toHom = 𝟙 A) ↔ ∀ p n, F.piece p n ≤ F'.piece p n := by
  constructor
  · rintro ⟨φ, hφ⟩ p n x hx
    have h := φ.map_piece p n x hx
    rwa [hφ] at h
  · intro h
    exact ⟨ofLE h, rfl⟩

/-- The identity of `A`, from the filtration moved up by one to the filtration itself, induces
the zero map on every `E⁰_p`, although its chain map is the identity. -/
theorem grMap_ofLE_shift (p : ℤ) :
    (ofLE (F := shift F 1) (G := F) fun p n => F.mono (by omega) n).grMap p = 0 :=
  grMap_eq_zero_of_forall_mem _ p fun _ _ hx => hx

/-- For the filtrations by degree, the map induced on `E⁰_p` by a chain map `f` is `f` in degree
`p`, under the identifications `E⁰_{p,0}A = A_p` and `E⁰_{p,0}B = B_p`. -/
theorem grMap_byDegreeHom (f : A ⟶ B) (p : ℤ) (y : ((byDegree A).gr p).X p) :
    grEquivOfTopBot (byDegree B) p p (byDegree_piece_of_le B le_rfl)
        (byDegree_piece_of_lt B (by omega)) ((((byDegreeHom f).grMap p).f p).hom y) =
      (f.f p).hom (grEquivOfTopBot (byDegree A) p p (byDegree_piece_of_le A le_rfl)
        (byDegree_piece_of_lt A (by omega)) y) := by
  obtain ⟨x, rfl⟩ := gr_mk_surjective (byDegree A) p p y
  rfl

end General

/-- The identity of `twoComplex` is no map of filtered complexes from the one-step filtration to
the one-step filtration moved up by one: it does not carry `F_0A = A` into `0`. -/
theorem not_exists_toHom_eq_id :
    ¬ ∃ φ : Hom (oneStep twoComplex) (shift (oneStep twoComplex) 1), φ.toHom = 𝟙 twoComplex := by
  rw [exists_toHom_eq_id_iff]
  intro h
  have h0 := h 0 0
  rw [oneStep_piece_of_nonneg twoComplex le_rfl 0] at h0
  have h1 : (coord 0).symm 1 ∈ (oneStep twoComplex).piece (0 - 1) 0 := h0 Submodule.mem_top
  rw [oneStep_piece_of_neg twoComplex (by omega) 0, Submodule.mem_bot,
    LinearEquiv.map_eq_zero_iff] at h1
  exact one_ne_zero h1

/-- On `twoComplex` with the one-step filtration, the zero map and the identity differ, and so do
the maps that they induce on `E⁰_0`. -/
theorem grMap_zero_ne_grMap_id :
    (0 : Hom (oneStep twoComplex) (oneStep twoComplex)).grMap 0 ≠
      (Hom.id (oneStep twoComplex)).grMap 0 := by
  rw [grMap_zero, grMap_id]
  intro h
  obtain ⟨e, -⟩ := oneStep_gr_zero twoComplex
  have h1 := congrArg (fun g : (oneStep twoComplex).gr 0 ⟶ (oneStep twoComplex).gr 0 =>
    e 0 ((g.f 0).hom ((e 0).symm ((coord 0).symm 1)))) h
  simp only [HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_coe, id_eq,
    LinearEquiv.apply_symm_apply] at h1
  exact one_ne_zero ((LinearEquiv.map_eq_zero_iff _).1 h1.symm)

end ChainComplex.Filtration.FunctorialitySanity
