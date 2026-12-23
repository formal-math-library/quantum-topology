import Canon.Lemmas.AlgebraicGeometry.SeparatedEqualiserIdeal
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineOpenImmersion
import Canon.Lemmas.InfinityCat.CylinderComparison

/-!
# Pairs of points of a prestack with a separated underlying scheme

Let `X₀` be a separated scheme underlying a prestack `Z` with finitely many affine opens that hold
all points in fields.  On the ring of a pair of points there is an ideal killed at every point of
the diagonal: that of the equaliser of the two points of `X₀`.  A point in the field of a maximal
ideal containing it is a point of one affine open, which therefore holds both points near it.  So
functions each inverted only at pairs inside one affine open have a combination equal to one on
the diagonal.

## Main results

* `DerivedGeometry.exists_loci_of_isSeparated`: the functions on the pairs.
* `DerivedGeometry.hasAffineDiagonal_of_isSeparated_pointFunction`: so the diagonal is affine.
-/

universe u

open CategoryTheory Simplicial Limits Opposite SSet InfinityCat InfinityCat.LeftLocalization
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {B Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) {p : Y ⟶ B}

/-- The rings of the two values of maps over one base agree, and so do the maps along edges. -/
theorem exists_ring_eq_of_comp_eq {V : SSet.{u + 1}} {r₁ r₂ : V ⟶ Y} (hr : r₁ ≫ p = r₂ ≫ p) :
    ∃ h : ∀ z : V _⦋0⦌, pointRing π p (r₁.app _ z) = pointRing π (r₂ ≫ p) z,
      ∀ {z z' : V _⦋0⦌} (ε : SSet.Edge z z'),
        pointMap π p (ε.map r₁) ≫ eqToHom (h z') = eqToHom (h z) ≫ pointMap π (r₂ ≫ p) ε := by
  refine ⟨fun z => congrArg (fun m : V ⟶ B => nerveEquiv (π.app _ (m.app _ z))) hr,
    fun {z z'} ε => ?_⟩
  exact InfinityCat.homEquiv_comp_eqToHom_of_edge_eq.{u + 1, u} ((ε.map r₁).map (p ≫ π))
    (ε.map ((r₂ ≫ p) ≫ π))
    (congrArg (fun m : V ⟶ B => π.app _ (m.app _ z)) hr)
    (congrArg (fun m : V ⟶ B => π.app _ (m.app _ z')) hr)
    (congrArg (fun m : V ⟶ B => π.app _ (m.app _ ε.edge)) hr)

/-- Ideals that add up to everything give a combination of generators that a map killing the
second carries to one. -/
theorem exists_combination_of_span_sup_eq_top {A : Type*} [CommRing A] {G : Set A} {K : Ideal A}
    (h₀ : (0 : A) ∈ G) (h : Ideal.span G ⊔ K = ⊤) :
    ∃ (n : ℕ) (f c : Fin (n + 1) → A), (∀ j, f j ∈ G) ∧
      ∀ {B : Type u} [CommRing B] (φ : A →+* B), K ≤ RingHom.ker φ → φ (∑ j, c j * f j) = 1 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h.symm ▸ Submodule.mem_top : (1 : A) ∈ _)
  obtain ⟨N, c, f, hcf⟩ := Submodule.mem_span_set'.1 ha
  refine ⟨N, Fin.cons 0 fun l => (f l).1, Fin.cons 0 c, Fin.cases h₀ fun l => (f l).2,
    fun φ hφ => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
  refine Eq.trans ?_ ((congrArg φ hab).trans φ.map_one)
  rw [map_add, show φ b = 0 from hφ hb, add_zero, ← hcf]
  rfl

variable {s : ∀ x, (algSpec (CommRingCat.of k)).obj
    (op (pointRing π p x)) ⟶ X₀}
  (hsurj : ∀ (S : CommAlgCat.{u} k) (σ : (algSpec (CommRingCat.of k)).obj (op S) ⟶ X₀),
    ∃ v, ∃ j : pointRing π p v ≅ S,
      (algSpec _).map j.hom.op ≫ s v = σ ∧
      ∀ x (g : pointRing π p x ⟶
          pointRing π p v),
        (algSpec _).map g.op ≫ s x = s v →
          ∃ b : SSet.Edge x v, pointMap π p b = g)
  {n : ℕ} {P : Fin n → Set (Y _⦋0⦌)}
  (hP : ∀ i, IsZariskiOpen π p (P i))
  (hfield : ∀ x, IsField (pointRing π p x) → ∃ i, x ∈ P i)

include hsurj hP hfield in
/-- Near the maximal ideal of a point where two values agree, both values lie in one open. -/
theorem exists_notMem_of_isMaximal {V : SSet.{u + 1}} {r₁ r₂ : V ⟶ Y} {z : V _⦋0⦌}
    (hring : ∀ z', pointRing π p (r₁.app _ z') =
      pointRing π (r₂ ≫ p) z')
    (hedge : ∀ {z'} (ε : SSet.Edge z z'),
      pointMap π p (ε.map r₁) ≫ eqToHom (hring z') =
        eqToHom (hring z) ≫ pointMap π (r₂ ≫ p) ε)
    {M : Ideal (pointRing π (r₂ ≫ p) z)} (hM : M.IsMaximal)
    (hr : (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k M)).op ≫
        (algSpec _).map (eqToHom (hring z)).op ≫ s (r₁.app _ z) =
      (algSpec _).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k M)).op ≫ s (r₂.app _ z)) :
    ∃ f ∉ M, ∃ i, ∀ z' (ε : SSet.Edge z z'),
      IsUnit ((pointMap π (r₂ ≫ p) ε).hom f) →
        r₁.app _ z' ∈ P i ∧ r₂.app _ z' ∈ P i := by
  let S := algSpec (CommRingCat.of k)
  let d := r₂ ≫ p
  let x₁ := r₁.app _ z
  let x₂ := r₂.app _ z
  let A := pointRing π d z
  let i : pointRing π p x₁ ⟶ A := eqToHom (hring z)
  let g₂ : S.obj (op A) ⟶ X₀ := s x₂
  let κ := CommAlgCat.of k (A ⧸ M)
  let r : A ⟶ κ := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k M)
  obtain ⟨v, j, hj, hfull⟩ := hsurj κ (S.map r.op ≫ g₂)
  obtain ⟨i₀, hv⟩ := hfield v (MulEquiv.isField
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient M |>.1 hM)
    (CommAlgCat.algEquivOfIso j).toMulEquiv)
  have hv₂ : S.map (r ≫ j.inv).op ≫ g₂ = s v := by
    rw [op_comp, Functor.map_comp, Category.assoc, ← hj, ← Category.assoc, ← Functor.map_comp,
      ← op_comp, j.hom_inv_id, op_id, S.map_id]
    exact Category.id_comp _
  have hv₁ : S.map (i ≫ r ≫ j.inv).op ≫ s x₁ = s v := by
    rw [← hv₂, op_comp, Functor.map_comp, Category.assoc, op_comp, Functor.map_comp,
      Category.assoc, Category.assoc]
    exact congrArg (S.map j.inv.op ≫ ·) hr
  obtain ⟨b₁, hb₁⟩ := hfull x₁ _ hv₁
  obtain ⟨b₂, hb₂⟩ := hfull x₂ (r ≫ j.inv) hv₂
  obtain ⟨W₁, hW₁⟩ := hP i₀ x₁
  obtain ⟨W₂, hW₂⟩ := hP i₀ x₂
  let m : PrimeSpectrum A := ⟨M, hM.isPrime⟩
  let U : TopologicalSpace.Opens (PrimeSpectrum A) :=
    W₂ ⊓ TopologicalSpace.Opens.comap ⟨PrimeSpectrum.comap i.hom.toRingHom, by fun_prop⟩ W₁
  have hpt : ∀ q : PrimeSpectrum κ, PrimeSpectrum.comap r.hom.toRingHom q = m := fun q => by
    refine PrimeSpectrum.ext (hM.eq_of_le (PrimeSpectrum.comap r.hom.toRingHom q).2.ne_top
      fun a ha => ?_).symm
    change Ideal.Quotient.mk M a ∈ q.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact q.asIdeal.zero_mem
  obtain ⟨q₀⟩ : Nonempty (PrimeSpectrum κ) :=
    have := Ideal.Quotient.nontrivial_iff.2 hM.ne_top
    inferInstanceAs (Nonempty (PrimeSpectrum (A ⧸ M)))
  obtain ⟨q₁, hq₁⟩ := Prestack.surjective_comap_of_isIso j.inv q₀
  have hcomap : ∀ {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C) (q : PrimeSpectrum C),
      PrimeSpectrum.comap (f ≫ g).hom.toRingHom q =
        PrimeSpectrum.comap f.hom.toRingHom (PrimeSpectrum.comap g.hom.toRingHom q) :=
    fun _ _ _ => rfl
  have hmU : m ∈ U := by
    refine ⟨(hW₂ v b₂).1 hv ⟨q₁, ?_⟩, (hW₁ v b₁).1 hv ⟨q₁, ?_⟩⟩
    · rw [hb₂]
      exact (hcomap r j.inv q₁).trans ((congrArg _ hq₁).trans (hpt q₀))
    · rw [hb₁]
      exact (hcomap i (r ≫ j.inv) q₁).trans
        (congrArg _ ((hcomap r j.inv q₁).trans ((congrArg _ hq₁).trans (hpt q₀))))
  obtain ⟨_, ⟨f, rfl⟩, hmf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hmU U.isOpen
  refine ⟨f, hmf, i₀, fun z' ε hu => ?_⟩
  have hin : ∀ q, PrimeSpectrum.comap (pointMap π d ε).hom.toRingHom q ∈ U := fun q =>
    hfU fun hf => q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hf hu)
  refine ⟨(hW₁ _ (ε.map r₁)).2 ?_, (hW₂ _ (ε.map r₂)).2 ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨q', rfl⟩ := Prestack.surjective_comap_of_isIso (eqToHom (hring z')) q
    rw [← hcomap, hedge ε, hcomap]
    exact (hin q').2
  · rintro _ ⟨q, rfl⟩
    exact (hin q).1

variable [SSet.Quasicategory B] (hp : SSet.leftFibrations p) (hd : HasBasicDescent π p)
  (hπ : HasLocalisations π)
  (hinit : ∃ o : B _⦋0⦌, IsStronglyInitial o)

include hsurj hP hfield hp hd hπ hinit in
/-- Some affine open holds all points over the zero ring. -/
theorem exists_affine_of_subsingleton (hQ : ∀ i, IsAffineSubprestack (P i)) :
    ∃ Q : Set (Y _⦋0⦌), (∀ x y, SSet.Edge x y → x ∈ Q → y ∈ Q) ∧
      (∃ o : (InfinityCat.fullSubcomplex Y Q : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial o) ∧
      ∀ x, Subsingleton (pointRing π p x) → x ∈ Q := by
  rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨i₀⟩⟩
  · have hsub : ∀ x, Subsingleton (pointRing π p x) := fun x => by
      by_contra hx
      have : Nontrivial (pointRing π p x) := not_subsingleton_iff_nontrivial.1 hx
      obtain ⟨M, hM⟩ := Ideal.exists_maximal (pointRing π p x)
      obtain ⟨v, j, -, -⟩ := hsurj (CommAlgCat.of k (pointRing π p x ⧸ M))
        ((algSpec _).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k M)).op ≫ s x)
      exact (hfield v (MulEquiv.isField
        (Ideal.Quotient.maximal_ideal_iff_isField_quotient M |>.1 hM)
        (CommAlgCat.algEquivOfIso j).toMulEquiv)).elim fun i _ => h.elim i
    obtain ⟨y, hy⟩ := exists_isStronglyInitial_of_subsingleton hπ hp hd hinit hsub
    exact ⟨Set.univ, fun _ _ _ _ => Set.mem_univ _, ⟨_, isStronglyInitial_univ hy⟩,
      fun _ _ => Set.mem_univ _⟩
  · refine ⟨P i₀, fun _ _ ε hx => (hP i₀).mem_of_edge ε hx, hQ i₀, fun x hx => ?_⟩
    obtain ⟨W, hW⟩ := hP i₀ x
    refine (hW x (SSet.Edge.id x)).2 fun q _ => ?_
    exact IsEmpty.elim (inferInstance : IsEmpty (PrimeSpectrum (pointRing π p x))) q

include hsurj hP hfield hp hd hπ hinit in
/-- **Pairs of points with a separated underlying scheme.**  For two maps `r₁`, `r₂` over the
algebras into the points, each point `z` has functions on its ring, each inverted only where both
values lie in one affine open, with a combination equal to one where the values agree. -/
theorem exists_loci_of_isSeparated
    (hQ : ∀ i, IsAffineSubprestack (P i))
    (hnat : ∀ x y (c : SSet.Edge x y), (algSpec _).map (pointMap π p c).op ≫ s x = s y)
    [IsSeparated X₀.hom] {V : SSet.{u + 1}}
    {r₁ r₂ : V ⟶ Y} (hr : r₁ ≫ p = r₂ ≫ p) (z : V _⦋0⦌) :
    ∃ (n : ℕ) (f c : Fin (n + 1) → pointRing π (r₂ ≫ p) z),
      (∀ j, ∃ P : Set (Y _⦋0⦌), (∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) ∧
        (∃ o : (InfinityCat.fullSubcomplex Y P : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial o) ∧
        ∀ z' (c : SSet.Edge z z'),
          IsUnit ((pointMap π (r₂ ≫ p) c).hom (f j)) →
            r₁.app _ z' ∈ P ∧ r₂.app _ z' ∈ P) ∧
      ∀ (z' : V _⦋0⦌) (ε : SSet.Edge z z'), r₁.app _ z' = r₂.app _ z' →
        (pointMap π (r₂ ≫ p) ε).hom (∑ j, c j * f j) = 1 := by
  let d := r₂ ≫ p
  let S := algSpec (CommRingCat.of k)
  let x₁ := r₁.app _ z
  let x₂ := r₂.app _ z
  obtain ⟨hring, hedge⟩ := exists_ring_eq_of_comp_eq π hr
  let A := pointRing π d z
  let i : pointRing π p x₁ ⟶ A := eqToHom (hring z)
  let g₁ := S.map i.op ≫ s x₁
  let g₂ : S.obj (op A) ⟶ X₀ := s x₂
  obtain ⟨K, hK⟩ := exists_ideal_forall_map_comp_eq_iff g₁ g₂
  -- the diagonal kills the ideal
  have hdiag : ∀ y (ε : SSet.Edge z y), r₁.app _ y = r₂.app _ y →
      K ≤ RingHom.ker (pointMap π d ε).hom.toRingHom := fun y ε hy => by
    refine (hK _ _).1 ?_
    have h₂ : S.map (pointMap π d ε).op ≫ g₂ = s (r₂.app _ _) :=
      hnat _ _ (ε.map r₂)
    refine Eq.trans ?_ h₂.symm
    change S.map (pointMap π d ε).op ≫ S.map i.op ≫ s x₁ = _
    rw [← Category.assoc, ← Functor.map_comp, ← op_comp, ← hedge ε, op_comp, Functor.map_comp,
      Category.assoc, hnat _ _ (ε.map r₁)]
    have key : ∀ {a b : Y _⦋0⦌} (_ : a = b)
        (h : pointRing π p a = pointRing π p b), S.map (eqToHom h).op ≫ s a = s b := by
      rintro a _ rfl h
      rw [eqToHom_refl, op_id, S.map_id]
      exact Category.id_comp _
    exact key hy _
  -- functions inverted inside one affine open
  let G : Set A := {f | ∃ Q : Set (Y _⦋0⦌), (∀ x y, SSet.Edge x y → x ∈ Q → y ∈ Q) ∧
    (∃ o : (InfinityCat.fullSubcomplex Y Q : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial o) ∧
    ∀ z' (ε : SSet.Edge z z'), IsUnit ((pointMap π d ε).hom f) →
      r₁.app _ z' ∈ Q ∧ r₂.app _ z' ∈ Q}
  have hG₀ : (0 : A) ∈ G := by
    obtain ⟨Q, hQ, hQi, hmem⟩ := exists_affine_of_subsingleton π hsurj hP hfield hp
      hd hπ hinit hQ
    refine ⟨Q, hQ, hQi, fun z' ε hu => ?_⟩
    rw [map_zero, isUnit_zero_iff] at hu
    have : Subsingleton (pointRing π p (r₂.app _ z')) := subsingleton_of_zero_eq_one hu
    exact ⟨hmem _ (by rw [hring z']; exact this), hmem _ this⟩
  have hspan : Ideal.span G ⊔ K = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨f, hf, i₀, hi₀⟩ := exists_notMem_of_isMaximal π hsurj hP hfield hring
      hedge hM ((hK _ _).2 fun a ha =>
        Ideal.Quotient.eq_zero_iff_mem.2 (hle (Submodule.mem_sup_right ha)))
    exact hf (hle (Submodule.mem_sup_left (Ideal.subset_span
      ⟨P i₀, fun _ _ ε hx => (hP i₀).mem_of_edge ε hx, hQ i₀, hi₀⟩)))
  obtain ⟨N, f, c, hf, hsum⟩ := exists_combination_of_span_sup_eq_top hG₀ hspan
  exact ⟨N, f, c, hf, fun y ε hy => hsum _ (hdiag y ε hy)⟩

include hsurj hP hfield hp hd hπ hinit in
/-- **A left fibration with natural points in a separated scheme has affine diagonal**, if its
affine opens hold all points in fields. -/
theorem hasAffineDiagonal_of_isSeparated_pointFunction
    (hrep : ∀ t : B _⦋0⦌, HasBasicDescent π (sliceEnd t)) (hglue : HasGluedAlgebras π)
    (hpush : InfinityCat.HasColimitsOfShape
      (Limits.pushout InfinityCat.intervalZero.{u + 1} InfinityCat.intervalZero.{u + 1}) B)
    (hQ : ∀ i, IsAffineSubprestack (P i))
    (hnat : ∀ x y (c : SSet.Edge x y), (algSpec _).map (pointMap π p c).op ≫ s x = s y)
    [IsSeparated X₀.hom] : HasAffineDiagonal p := by
  refine hasAffineDiagonal_of_loci hπ hp hd hrep hglue hpush hinit fun z => ?_
  obtain ⟨N, f, c, hf, hsum⟩ := exists_loci_of_isSeparated π hsurj hP hfield hp hd hπ hinit hQ hnat
    Limits.pullback.condition z
  exact ⟨N, f, c, hf, fun y ε => hsum _ ε
    ((congrArg (fun g : Y ⟶ Y => g.app _ y) (Limits.pullback.diagonal_fst p)).trans
      (congrArg (fun g : Y ⟶ Y => g.app _ y) (Limits.pullback.diagonal_snd p)).symm)⟩

end DerivedGeometry

end
