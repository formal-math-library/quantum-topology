import Canon.Lemmas.ComplementaryLemmas.Spectral.KilledProducts

/-!
# Exactness and naturality of the boundary maps of Mayer and Vietoris

* `ComplementaryLemmas.exists_mayerVietorisBoundary_eq`: a class that vanishes on both parts of a cover is
  a boundary; `ComplementaryLemmas.pull_mayerVietorisBoundary_compl` and
  `ComplementaryLemmas.pull_mayerVietorisBoundary_subset`: a boundary vanishes on both parts.
* `ComplementaryLemmas.pull_mayerVietorisBoundary`: naturality.
-/

universe u

open CategoryTheory Opposite TopPair GeneralizedCohomologyTheory

namespace ComplementaryLemmas

variable (E : CohomologyTheory.{u}) {X : TopCat.{u}} {B U : Set X} (h : closure U ⊆ interior B)

/-- The pair of the complement of `U` and the intersection of the two parts of the cover. -/
abbrev complPair {X : TopCat.{u}} (B U : Set X) : TopPair.{u} :=
  ofSubset (X := TopCat.of ↥Uᶜ) (Subtype.val ⁻¹' B)

/-- Restriction along a composite of maps of pairs. -/
theorem map_map_comp (n : ℤ) {P Q W : TopPair.{u}} (f : P ⟶ Q) (g : Q ⟶ W)
    (w : (E.A n).obj (op W)) :
    ((E.A n).map f.op).hom (((E.A n).map g.op).hom w) = ((E.A n).map (f ≫ g).op).hom w :=
  congrArg (fun q => q.hom w) ((E.A n).map_comp g.op f.op).symm

/-- The two maps from the complement of `U` to the pair `(X, B)` are equal. -/
theorem incl_map_comp_j :
    incl.map (Hom.fst (excisionMap X B U)) ≫ j (ofSubset B) =
      j (complPair B U) ≫ excisionMap X B U := by
  ext x
  · exact x.elim
  · rfl

/-- The class of the pair `(X, B)` from which a boundary comes. -/
theorem exists_pairClass (n : ℤ) (u : (incl.op ⋙ E.A n).obj (op (complPair B U).snd)) :
    ∃ w : (E.A (n + 1)).obj (op (ofSubset B)),
      ((E.A (n + 1)).map (excisionMap X B U).op).hom w = ((E.δ n).app (op (complPair B U))).hom u ∧
        mayerVietorisBoundary E h n u = ((E.A (n + 1)).map (j (ofSubset B)).op).hom w := by
  have hE := E.excision (n + 1) X B U h
  refine ⟨(inv ((E.A (n + 1)).map (excisionMap X B U).op)).hom
    (((E.δ n).app (op (complPair B U))).hom u), ?_, rfl⟩
  exact congrArg (fun q => q.hom (((E.δ n).app (op (complPair B U))).hom u))
    (IsIso.inv_hom_id ((E.A (n + 1)).map (excisionMap X B U).op))

include h in
/-- Excision is injective. -/
theorem eq_of_map_excisionMap_eq (n : ℤ) {w w' : (E.A n).obj (op (ofSubset B))}
    (hw : ((E.A n).map (excisionMap X B U).op).hom w =
      ((E.A n).map (excisionMap X B U).op).hom w') : w = w' := by
  have hE := E.excision n X B U h
  have hi (x) : (inv ((E.A n).map (excisionMap X B U).op)).hom
      (((E.A n).map (excisionMap X B U).op).hom x) = x :=
    congrArg (fun q => q.hom x) (IsIso.hom_inv_id ((E.A n).map (excisionMap X B U).op))
  rw [← hi w, hw, hi]

/-- A boundary vanishes on the subset `B`. -/
theorem pull_mayerVietorisBoundary_subset (n : ℤ)
    (u : (incl.op ⋙ E.A n).obj (op (complPair B U).snd)) :
    pull E (n + 1) (ofSubset B).map (mayerVietorisBoundary E h n u) = 0 := by
  obtain ⟨w, -, hw⟩ := exists_pairClass E h n u
  rw [hw]
  exact (E.exact_left (n + 1) (ofSubset B) _).2 ⟨w, rfl⟩

/-- A boundary vanishes on the complement of `U`. -/
theorem pull_mayerVietorisBoundary_compl (n : ℤ)
    (u : (incl.op ⋙ E.A n).obj (op (complPair B U).snd)) :
    pull E (n + 1) (Hom.fst (excisionMap X B U)) (mayerVietorisBoundary E h n u) = 0 := by
  obtain ⟨w, hw, hw'⟩ := exists_pairClass E h n u
  rw [hw']
  refine (map_map_comp E (n + 1) (incl.map (Hom.fst (excisionMap X B U))) (j (ofSubset B))
    w).trans ?_
  rw [incl_map_comp_j]
  refine (map_map_comp E (n + 1) _ _ w).symm.trans ((congrArg _ hw).trans ?_)
  exact (E.exact_right n (complPair B U) _).2 ⟨u, rfl⟩

/-- A class that vanishes on both parts is a boundary. -/
theorem exists_mayerVietorisBoundary_eq (n : ℤ) (c : (incl.op ⋙ E.A (n + 1)).obj (op X))
    (hB : pull E (n + 1) (ofSubset B).map c = 0)
    (hU : pull E (n + 1) (Hom.fst (excisionMap X B U)) c = 0) :
    ∃ u, mayerVietorisBoundary E h n u = c := by
  obtain ⟨w, rfl⟩ := (E.exact_left (n + 1) (ofSubset B) c).1 hB
  have hw : ((E.A (n + 1)).map (j (complPair B U)).op).hom
      (((E.A (n + 1)).map (excisionMap X B U).op).hom w) = 0 := by
    rw [map_map_comp, ← incl_map_comp_j, ← map_map_comp]
    exact hU
  obtain ⟨u, hu⟩ := (E.exact_right n (complPair B U) _).1 hw
  obtain ⟨w', h₁, h₂⟩ := exists_pairClass E h n u
  exact ⟨u, h₂.trans (congrArg _ (eq_of_map_excisionMap_eq E h (n + 1) (h₁.trans hu)))⟩

/-- Naturality of the boundary maps, for a map `f` that respects the two parts of the covers and the
map `g` that it induces on the intersections. -/
theorem pull_mayerVietorisBoundary {X' : TopCat.{u}} {B' U' : Set X'}
    (h' : closure U' ⊆ interior B') (f : X ⟶ X') (hB : Set.MapsTo f B B') (hU : Set.MapsTo f Uᶜ U'ᶜ)
    (g : (complPair B U).snd ⟶ (complPair B' U').snd) (hg : ∀ x, (g x).1.1 = f x.1.1) (n : ℤ)
    (u : (incl.op ⋙ E.A n).obj (op (complPair B' U').snd)) :
    pull E (n + 1) f (mayerVietorisBoundary E h' n u) =
      mayerVietorisBoundary E h n (pull E n g u) := by
  let φ : ofSubset B ⟶ ofSubset B' :=
    TopPair.ofHom f (TopCat.ofHom ⟨fun x => ⟨f x.1, hB x.2⟩, by fun_prop⟩)
  let ψ : complPair B U ⟶ complPair B' U' :=
    TopPair.ofHom (TopCat.ofHom ⟨fun x => ⟨f x.1, hU x.2⟩, by fun_prop⟩) g (by
      ext x
      exact Subtype.ext (hg x))
  have e : ψ ≫ excisionMap X' B' U' = excisionMap X B U ≫ φ := by
    ext x
    · exact Subtype.ext (hg x)
    · rfl
  obtain ⟨w', h₁', h₂'⟩ := exists_pairClass E h' n u
  obtain ⟨w, h₁, h₂⟩ := exists_pairClass E h n (pull E n g u)
  rw [h₂, h₂']
  have hw : ((E.A (n + 1)).map φ.op).hom w' = w := by
    refine eq_of_map_excisionMap_eq E h (n + 1) ?_
    rw [map_map_comp, ← e, ← map_map_comp, h₁', h₁]
    exact congrArg (fun q => q.hom u) ((E.δ n).naturality ψ.op).symm
  have e' : incl.map f ≫ j (ofSubset B') = j (ofSubset B) ≫ φ := by
    ext x
    · exact x.elim
    · rfl
  refine (map_map_comp E (n + 1) (incl.map f) (j (ofSubset B')) w').trans ?_
  exact (congrArg (fun q => ((E.A (n + 1)).map q.op).hom w') e').trans
    ((map_map_comp E (n + 1) (j (ofSubset B)) φ w').symm.trans (congrArg _ hw))

/-! ### The same in terms of the four inclusions -/

/-- The intersection of the two parts. -/
abbrev inter (B U : Set X) : TopCat.{u} := TopCat.of ↥(Subtype.val ⁻¹' B : Set ↥Uᶜ)

/-- The inclusion of the complement of `U`. -/
def complIncl (U : Set X) : TopCat.of ↥Uᶜ ⟶ X := TopCat.ofHom ⟨fun x => x.1, by fun_prop⟩

/-- The inclusion of `B`. -/
def subsetIncl (B : Set X) : TopCat.of ↥B ⟶ X := TopCat.ofHom ⟨fun x => x.1, by fun_prop⟩

/-- The inclusion of the intersection in the complement of `U`. -/
def interCompl (B U : Set X) : inter B U ⟶ TopCat.of ↥Uᶜ :=
  TopCat.ofHom ⟨fun x => x.1, by fun_prop⟩

/-- The inclusion of the intersection in `B`. -/
def interSubset (B U : Set X) : inter B U ⟶ TopCat.of ↥B :=
  TopCat.ofHom ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩

/-- The boundary map. -/
noncomputable def boundary (n : ℤ) :
    (incl.op ⋙ E.A n).obj (op (inter B U)) →+ (incl.op ⋙ E.A (n + 1)).obj (op X) :=
  mayerVietorisBoundary E h n

/-- Exactness at the classes of the intersection. -/
theorem boundary_eq_zero_iff (n : ℤ) (u : (incl.op ⋙ E.A n).obj (op (inter B U))) :
    boundary E h n u = 0 ↔ ∃ (a : (incl.op ⋙ E.A n).obj (op (TopCat.of ↥Uᶜ)))
      (b : (incl.op ⋙ E.A n).obj (op (TopCat.of ↥B))),
      u = pull E n (interCompl B U) a + pull E n (interSubset B U) b :=
  mayerVietorisBoundary_eq_zero_iff E h n u

/-- Exactness at the classes of the space. -/
theorem exists_boundary_eq_iff (n : ℤ) (c : (incl.op ⋙ E.A (n + 1)).obj (op X)) :
    (∃ u, boundary E h n u = c) ↔
      pull E (n + 1) (complIncl U) c = 0 ∧ pull E (n + 1) (subsetIncl B) c = 0 := by
  refine ⟨?_, fun hc => exists_mayerVietorisBoundary_eq E h n c hc.2 hc.1⟩
  rintro ⟨u, rfl⟩
  exact ⟨pull_mayerVietorisBoundary_compl E h n u, pull_mayerVietorisBoundary_subset E h n u⟩

/-- Naturality. -/
theorem pull_boundary {X' : TopCat.{u}} {B' U' : Set X'} (h' : closure U' ⊆ interior B')
    (f : X ⟶ X') (hB : Set.MapsTo f B B') (hU : Set.MapsTo f Uᶜ U'ᶜ)
    (g : inter B U ⟶ inter B' U') (hg : ∀ x, (g x).1.1 = f x.1.1) (n : ℤ)
    (u : (incl.op ⋙ E.A n).obj (op (inter B' U'))) :
    pull E (n + 1) f (boundary E h' n u) = boundary E h n (pull E n g u) :=
  pull_mayerVietorisBoundary E h h' f hB hU g hg n u

/-- Linearity, in a theory with linear boundary maps. -/
theorem boundary_mul {E : MultiplicativeCohomologyTheory.{u}} (hE : IsBoundaryLinear E)
    (h : closure U ⊆ interior B) {n m k : ℤ} (e : n + m = k) (e' : n + 1 + m = k + 1)
    (u : (incl.op ⋙ E.A n).obj (op (inter B U))) (v : (incl.op ⋙ E.A m).obj (op X)) :
    boundary E.toCohomologyTheory h k
        (E.mul _ e u (pull E.toCohomologyTheory m (interCompl B U ≫ complIncl U) v)) =
      E.mul X e' (boundary E.toCohomologyTheory h n u) v :=
  hE h e e' u v

end ComplementaryLemmas
