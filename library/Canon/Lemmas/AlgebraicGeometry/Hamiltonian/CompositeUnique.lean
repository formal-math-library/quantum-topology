/-
The composite of Hamiltonian algebras depends only on their isomorphism classes.
-/
import Canon.Lemmas.FurtherNotions.Hamiltonian.Outer

/-!
# Uniqueness of the composite

Isomorphisms of two pairs of Hamiltonian algebras carry the moment ideal and the functions
invariant modulo it of one pair to those of the other, so that the composites are quotients of
one algebra by one ideal.

## Main results

* `HamiltonianAlgebra.IsComposite.isomorphic`,
  `HamiltonianAlgebra.IsReducedComposite.isomorphic`: composites of isomorphic pairs are
  isomorphic.
-/

noncomputable section

open TensorProduct FurtherNotions.Hamiltonian

namespace Supplements.Hamiltonian

/-- Isomorphisms of the factors that commute with maps of the factors commute with their product. -/
theorem congr_map {A A' B B' : Type} [CommRing A] [Algebra ℂ A] [CommRing A'] [Algebra ℂ A']
    [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B'] {e : A ≃ₐ[ℂ] A'} {f : B ≃ₐ[ℂ] B'}
    {φ : A →ₐ[ℂ] A} {φ' : A' →ₐ[ℂ] A'} {ψ : B →ₐ[ℂ] B} {ψ' : B' →ₐ[ℂ] B'}
    (he : ∀ x, e (φ x) = φ' (e x)) (hf : ∀ y, f (ψ y) = ψ' (f y)) (z : A ⊗[ℂ] B) :
    Algebra.TensorProduct.congr e f (Algebra.TensorProduct.map φ ψ z) =
      Algebra.TensorProduct.map φ' ψ' (Algebra.TensorProduct.congr e f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y => exact congrArg₂ (· ⊗ₜ[ℂ] ·) (he x) (hf y)

end Supplements.Hamiltonian

namespace HamiltonianAlgebra

open Supplements.Hamiltonian (congr_map)

variable {ι κ μ : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : μ → ComplexAlgebraicGroup} {X X' : HamiltonianAlgebra (Sum.elim a b)}
  {Y Y' : HamiltonianAlgebra (Sum.elim b c)} {Z Z' : HamiltonianAlgebra (Sum.elim a c)}

/-- Isomorphisms of the factors respect the bracket on the product. -/
theorem congr_tensorProduct_bracket (e : X.carrier ≃ₐ[ℂ] X'.carrier)
    (he : ∀ u v, e (X.poisson.bracket u v) = X'.poisson.bracket (e u) (e v))
    (f : Y.carrier ≃ₐ[ℂ] Y'.carrier)
    (hf : ∀ u v, f (Y.poisson.bracket u v) = Y'.poisson.bracket (f u) (f v))
    (z w : X.carrier ⊗[ℂ] Y.carrier) :
    Algebra.TensorProduct.congr e f ((X.poisson.tensorProduct Y.poisson).bracket z w) =
      (X'.poisson.tensorProduct Y'.poisson).bracket (Algebra.TensorProduct.congr e f z)
        (Algebra.TensorProduct.congr e f w) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | tmul u v =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | tmul u' v' =>
      simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, he, hf]

/-- An isomorphism of pairs carries the moment ideal of one to that of the other. -/
theorem congr_mem_momentIdeal_iff (e : X.carrier ≃ₐ[ℂ] X'.carrier)
    (hemom : ∀ i ξ, e ((X.action i).comoment ξ) = (X'.action i).comoment ξ)
    (f : Y.carrier ≃ₐ[ℂ] Y'.carrier)
    (hfmom : ∀ i ξ, f ((Y.action i).comoment ξ) = (Y'.action i).comoment ξ)
    (z : X.carrier ⊗[ℂ] Y.carrier) :
    Algebra.TensorProduct.congr e f z ∈ momentIdeal X' Y' ↔ z ∈ momentIdeal X Y := by
  set E := Algebra.TensorProduct.congr e f
  have hEI : (momentIdeal X Y).map E.toRingEquiv.toRingHom = momentIdeal X' Y' := by
    rw [momentIdeal, momentIdeal, Ideal.map_span]
    congr 1
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun p ↦ ?_)
    refine (map_add E _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact congrArg₂ (· ⊗ₜ[ℂ] ·) (hemom (.inr p.1) p.2) (map_one f)
    · exact congrArg₂ (· ⊗ₜ[ℂ] ·) (map_one e) (hfmom (.inl p.1) p.2)
  rw [← hEI]
  exact Ideal.apply_mem_of_equiv_iff (f := E.toRingEquiv)

/-- Isomorphisms of the factors carry the functions invariant modulo an ideal to those invariant
modulo the corresponding ideal. -/
theorem congr_mem_invariantsModulo_iff {I : Ideal (X.carrier ⊗[ℂ] Y.carrier)}
    {I' : Ideal (X'.carrier ⊗[ℂ] Y'.carrier)} (e : X.carrier ≃ₐ[ℂ] X'.carrier)
    (heact : ∀ i g u, e ((X.action i).act g u) = (X'.action i).act g (e u))
    (f : Y.carrier ≃ₐ[ℂ] Y'.carrier)
    (hfact : ∀ i g u, f ((Y.action i).act g u) = (Y'.action i).act g (f u))
    (hI : ∀ z, Algebra.TensorProduct.congr e f z ∈ I' ↔ z ∈ I) (z : X.carrier ⊗[ℂ] Y.carrier) :
    Algebra.TensorProduct.congr e f z ∈ invariantsModulo X' Y' I' ↔ z ∈ invariantsModulo X Y I := by
  have hdiag : ∀ k g z, Algebra.TensorProduct.congr e f (diagonalAct X Y k g z) =
      diagonalAct X' Y' k g (Algebra.TensorProduct.congr e f z) := fun k g ↦
    congr_map (heact (.inr k) g) (hfact (.inl k) g)
  exact forall_congr' fun k ↦ forall_congr' fun g ↦ by rw [← hdiag, ← map_sub, hI]

/-- Subquotients of isomorphic algebras by matching ideals are isomorphic, by a map that goes with
that of the algebras. -/
theorem exists_algEquiv_of_isSubquotient {W W' : HamiltonianAlgebra (Sum.elim a c)}
    {I : Ideal W.carrier} {I' : Ideal W'.carrier} {T N : Subalgebra ℂ W.carrier}
    {T' N' : Subalgebra ℂ W'.carrier} {π : N →ₐ[ℂ] Z.carrier} {π' : N' →ₐ[ℂ] Z'.carrier}
    (h : IsSubquotient W Z I T π) (h' : IsSubquotient W' Z' I' T' π')
    (e : W.carrier ≃ₐ[ℂ] W'.carrier)
    (hbr : ∀ u v, e (W.poisson.bracket u v) = W'.poisson.bracket (e u) (e v))
    (hact : ∀ i g u, e ((W.action i).act g u) = (W'.action i).act g (e u))
    (hmom : ∀ i ξ, e ((W.action i).comoment ξ) = (W'.action i).comoment ξ)
    (hI : ∀ z, e z ∈ I' ↔ z ∈ I) (hT : ∀ z, e z ∈ T' ↔ z ∈ T) (hN : ∀ z, e z ∈ N' ↔ z ∈ N) :
    ∃ f : Z.carrier ≃ₐ[ℂ] Z'.carrier,
      (∀ (r : N) (r' : N'), e r.1 = r'.1 → f (π r) = π' r') ∧
      (∀ x y, f (Z.poisson.bracket x y) = Z'.poisson.bracket (f x) (f y)) ∧
      (∀ i k x, f ((Z.action i).act k x) = (Z'.action i).act k (f x)) ∧
      ∀ i ξ, f ((Z.action i).comoment ξ) = (Z'.action i).comoment ξ := by
  let E : N → N' := fun r ↦ ⟨e r.1, (hN r.1).2 r.2⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : N →ₐ[ℂ] Z'.carrier, ∀ (r : N) (r' : N'), e r.1 = r'.1 → ρ r = π' r' := by
    refine ⟨π'.comp ((e.toAlgHom.comp N.val).codRestrict N' fun r ↦ (hN r.1).2 r.2),
      fun r r' hr ↦ ?_⟩
    obtain rfl : (⟨e r.1, (hN r.1).2 r.2⟩ : N') = r' := Subtype.ext hr
    rfl
  have hρ0 : ∀ r : N, ρ r = 0 ↔ π r = 0 := fun r ↦ by
    rw [hρ r (E r) rfl]
    exact (h'.eq_zero_iff (E r)).trans ((hI r.1).trans (h.eq_zero_iff r).symm)
  have key : ∀ r r' : N, ρ r = ρ r' ↔ π r = π r' := fun r r' ↦ by
    simpa only [map_sub, sub_eq_zero] using hρ0 (r - r')
  have hsurj : ∀ x, ∃ r, π r = x := h.surjective
  choose s hs using hsurj
  have hsr : ∀ (r : N) (x : Z.carrier), π r = x → ρ (s x) = ρ r := fun r x hr ↦
    (key (s x) r).2 ((hs x).trans hr.symm)
  obtain ⟨F, hF⟩ : ∃ F : Z.carrier →ₐ[ℂ] Z'.carrier, ∀ r, F (π r) = ρ r :=
    ⟨{ toFun := fun x ↦ ρ (s x)
       map_one' := (hsr 1 1 (map_one π)).trans (map_one ρ)
       map_mul' := fun x y ↦
        (hsr (s x * s y) (x * y) (by rw [map_mul, hs, hs])).trans (map_mul ρ _ _)
       map_zero' := (hsr 0 0 (map_zero π)).trans (map_zero ρ)
       map_add' := fun x y ↦
        (hsr (s x + s y) (x + y) (by rw [map_add, hs, hs])).trans (map_add ρ _ _)
       commutes' := fun t ↦ (hsr (algebraMap ℂ N t) _ (π.commutes t)).trans (ρ.commutes t) },
      fun r ↦ hsr r (π r) rfl⟩
  have hinj : Function.Injective F := (injective_iff_map_eq_zero F).2 fun x hx ↦ by
    obtain ⟨r, rfl⟩ := h.surjective x
    exact (hρ0 r).1 ((hF r).symm.trans hx)
  have hFsurj : Function.Surjective F := fun y ↦ by
    obtain ⟨r', rfl⟩ := h'.surjective y
    have hr : e.symm r'.1 ∈ N := (hN _).1 (by rw [e.apply_symm_apply]; exact r'.2)
    exact ⟨π ⟨e.symm r'.1, hr⟩, (hF _).trans (hρ _ r' (e.apply_symm_apply r'.1))⟩
  obtain ⟨f, hf⟩ : ∃ f : Z.carrier ≃ₐ[ℂ] Z'.carrier,
      ∀ (r : N) (r' : N'), e r.1 = r'.1 → f (π r) = π' r' :=
    ⟨AlgEquiv.ofBijective F ⟨hinj, hFsurj⟩, fun r r' hr ↦ (hF r).trans (hρ r r' hr)⟩
  obtain ⟨-, -, hb, ha, hm⟩ := id h
  obtain ⟨-, -, hb', ha', hm'⟩ := id h'
  refine ⟨f, hf, fun x y ↦ ?_, fun i k x ↦ ?_, fun i ξ ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := h.exists_mem x
    obtain ⟨w, hw, rfl⟩ := h.exists_mem y
    obtain ⟨r, h₁, h₂⟩ := hb z w hz hw
    obtain ⟨r', h₁', h₂'⟩ := hb' (E z) (E w) ((hT z.1).2 hz) ((hT w.1).2 hw)
    rw [← h₂, hf r r' (((congrArg e h₁).trans (hbr _ _)).trans h₁'.symm), h₂',
      hf z (E z) rfl, hf w (E w) rfl]
  · obtain ⟨z, rfl⟩ := h.surjective x
    obtain ⟨r, h₁, h₂⟩ := ha i k z
    obtain ⟨r', h₁', h₂'⟩ := ha' i k (E z)
    rw [← h₂, hf r r' (((congrArg e h₁).trans (hact _ _ _)).trans h₁'.symm), h₂',
      hf z (E z) rfl]
  · obtain ⟨r, h₁, h₂⟩ := hm i ξ
    obtain ⟨r', h₁', h₂'⟩ := hm' i ξ
    rw [← h₂, hf r r' (((congrArg e h₁).trans (hmom i ξ)).trans h₁'.symm), h₂']

/-- Quotients of the invariant functions on the products of two isomorphic pairs by matching ideals
are isomorphic, by a map that goes with that of the products. -/
theorem exists_algEquiv_of_isSubquotient_outer {e : X.carrier ≃ₐ[ℂ] X'.carrier}
    (he : ∀ u v, e (X.poisson.bracket u v) = X'.poisson.bracket (e u) (e v))
    (heact : ∀ i g u, e ((X.action i).act g u) = (X'.action i).act g (e u))
    (hemom : ∀ i ξ, e ((X.action i).comoment ξ) = (X'.action i).comoment ξ)
    {f : Y.carrier ≃ₐ[ℂ] Y'.carrier}
    (hf : ∀ u v, f (Y.poisson.bracket u v) = Y'.poisson.bracket (f u) (f v))
    (hfact : ∀ i g u, f ((Y.action i).act g u) = (Y'.action i).act g (f u))
    (hfmom : ∀ i ξ, f ((Y.action i).comoment ξ) = (Y'.action i).comoment ξ)
    {J : Ideal (X.carrier ⊗[ℂ] Y.carrier)} {J' : Ideal (X'.carrier ⊗[ℂ] Y'.carrier)}
    (hJ : ∀ z, Algebra.TensorProduct.congr e f z ∈ J' ↔ z ∈ J)
    {π : invariantsModulo X Y J →ₐ[ℂ] Z.carrier} {π' : invariantsModulo X' Y' J' →ₐ[ℂ] Z'.carrier}
    (h : IsSubquotient (outer X Y) Z J (invariantsModulo X Y (momentIdeal X Y)) π)
    (h' : IsSubquotient (outer X' Y') Z' J' (invariantsModulo X' Y' (momentIdeal X' Y')) π') :
    ∃ g : Z.carrier ≃ₐ[ℂ] Z'.carrier,
      (∀ r r', Algebra.TensorProduct.congr e f r.1 = r'.1 → g (π r) = π' r') ∧
      (∀ x y, g (Z.poisson.bracket x y) = Z'.poisson.bracket (g x) (g y)) ∧
      (∀ i k x, g ((Z.action i).act k x) = (Z'.action i).act k (g x)) ∧
      ∀ i ξ, g ((Z.action i).comoment ξ) = (Z'.action i).comoment ξ := by
  refine exists_algEquiv_of_isSubquotient h h' (Algebra.TensorProduct.congr e f)
    (congr_tensorProduct_bracket e he f hf) ?_ ?_ hJ
    (congr_mem_invariantsModulo_iff e heact f hfact (congr_mem_momentIdeal_iff e hemom f hfmom))
    (congr_mem_invariantsModulo_iff e heact f hfact hJ)
  · rintro (i | m) g z
    · exact (congrArg _ (DFunLike.congr_fun (outer_act_inl i g) z)).trans
        ((congr_map (heact (.inl i) g) (fun _ ↦ rfl) z).trans
          (DFunLike.congr_fun (outer_act_inl i g) _).symm)
    · exact (congrArg _ (DFunLike.congr_fun (outer_act_inr m g) z)).trans
        ((congr_map (fun _ ↦ rfl) (hfact (.inr m) g) z).trans
          (DFunLike.congr_fun (outer_act_inr m g) _).symm)
  · rintro (i | m) ξ
    · exact congrArg₂ (· ⊗ₜ[ℂ] ·) (hemom (.inl i) ξ) (map_one f)
    · exact congrArg₂ (· ⊗ₜ[ℂ] ·) (map_one e) (hfmom (.inr m) ξ)

/-- Quotients of the invariant functions on the products of two isomorphic pairs by matching ideals
are isomorphic. -/
theorem isomorphic_of_isSubquotient_outer (hX : X.Isomorphic X') (hY : Y.Isomorphic Y')
    {J : Ideal (X.carrier ⊗[ℂ] Y.carrier)} {J' : Ideal (X'.carrier ⊗[ℂ] Y'.carrier)}
    (hJ : ∀ E : X.carrier ⊗[ℂ] Y.carrier ≃ₐ[ℂ] X'.carrier ⊗[ℂ] Y'.carrier,
      (∀ z, E z ∈ momentIdeal X' Y' ↔ z ∈ momentIdeal X Y) → ∀ z, E z ∈ J' ↔ z ∈ J)
    {π : invariantsModulo X Y J →ₐ[ℂ] Z.carrier} {π' : invariantsModulo X' Y' J' →ₐ[ℂ] Z'.carrier}
    (h : IsSubquotient (outer X Y) Z J (invariantsModulo X Y (momentIdeal X Y)) π)
    (h' : IsSubquotient (outer X' Y') Z' J' (invariantsModulo X' Y' (momentIdeal X' Y')) π') :
    Z.Isomorphic Z' := by
  obtain ⟨e, he, heact, hemom⟩ := isomorphic_iff.1 hX
  obtain ⟨f, hf, hfact, hfmom⟩ := isomorphic_iff.1 hY
  exact isomorphic_iff.2 ((exists_algEquiv_of_isSubquotient_outer he heact hemom hf hfact hfmom
    (hJ _ (congr_mem_momentIdeal_iff e hemom f hfmom)) h h').imp fun _ ↦ And.right)

/-- Composites of isomorphic pairs are isomorphic. -/
theorem IsComposite.isomorphic (hX : X.Isomorphic X') (hY : Y.Isomorphic Y')
    (hZ : IsComposite X Y Z) (hZ' : IsComposite X' Y' Z') : Z.Isomorphic Z' := by
  obtain ⟨_, h⟩ := isComposite_iff.1 hZ
  obtain ⟨_, h'⟩ := isComposite_iff.1 hZ'
  exact isomorphic_of_isSubquotient_outer hX hY (fun _ ↦ id) h h'

/-- Composites of isomorphic pairs through the reduced zero locus are isomorphic. -/
theorem IsReducedComposite.isomorphic (hX : X.Isomorphic X') (hY : Y.Isomorphic Y')
    (hZ : IsReducedComposite X Y Z) (hZ' : IsReducedComposite X' Y' Z') : Z.Isomorphic Z' := by
  obtain ⟨_, h⟩ := isReducedComposite_iff.1 hZ
  obtain ⟨_, h'⟩ := isReducedComposite_iff.1 hZ'
  exact isomorphic_of_isSubquotient_outer hX hY
    (fun E hE z ↦ by simp only [Ideal.mem_radical_iff, ← map_pow, hE]) h h'

end HamiltonianAlgebra
