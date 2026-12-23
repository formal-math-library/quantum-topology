import Canon.Lemmas.GeometricCanonicalBasis.FlagAction
import Canon.Lemmas.GeometricCanonicalBasis.FlagIrreducible
import Canon.Lemmas.GeometricCanonicalBasis.FlagPoints
import Canon.Lemmas.GeometricCanonicalBasis.FlagProper
import Canon.Lemmas.GeometricCanonicalBasis.FlagSchemeBasic
import Canon.Lemmas.GeometricCanonicalBasis.FlagSmooth
import Canon.FurtherNotions.GeometricCanonicalBasis.FlagScheme

/-!
# Tests for the variety of representations with a stable flag

* It is determined up to a unique isomorphism by the families of pairs over all schemes.
* Its points with values in a field `K` are the pairs of a family of matrices and a flag of graded
  subspaces of type `ν` that these matrices preserve, and `flagMap` forgets the flag. In particular
  this holds for the flags whose quotients are concentrated at one vertex each.
* For one arrow and a line at both of its ends the image of `flagMap` is everything or only zero,
  according to the order of the two quotients.
* With a single quotient the flag is no further datum: `flagMap` is an isomorphism.
* The variety is empty exactly when the members of `ν` do not add up to the dimension vector.
* It is smooth over `k`, of the dimension of the partial flag varieties at the vertices plus the
  number of free entries of block triangular matrices for the arrows. It is irreducible. The
  projection `flagMap` is proper, and equivariant for the automorphisms of the graded space.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis.FlagSchemeSanity

universe u

open CategoryTheory Opposite AlgebraicGeometry

variable {I Ω : Type u} [Finite I] (out inn : Ω → I) (k : Type u) [Field k] {m : ℕ} (d : I → ℕ)
  (ν : Fin m → I → ℕ)

/-- The variety is determined by the families of pairs over all schemes: any other scheme `Y` for
which the morphisms to it are these families has exactly one isomorphism with it that respects
them. -/
theorem existsUnique_iso {Y : Scheme.{u}}
    (E : (stableFlagFunctor out inn k d ν).RepresentableBy Y) :
    ∃! e : Y ≅ flagScheme out inn k d ν, ∀ (T : Scheme.{u}) (f : T ⟶ Y),
      (flagSchemeRepresentableBy out inn k d ν).homEquiv (f ≫ e.hom) = E.homEquiv f := by
  let E' := flagSchemeRepresentableBy out inn k d ν
  have h (T : Scheme.{u}) (f : T ⟶ Y) :
      E'.homEquiv (f ≫ (E.uniqueUpToIso E').hom) = E.homEquiv f := by
    have : (E.uniqueUpToIso E').hom = E'.homEquiv.symm (E.homEquiv (𝟙 Y)) := rfl
    rw [E'.homEquiv_comp, this, Equiv.apply_symm_apply, ← E.homEquiv_comp, Category.comp_id]
  refine ⟨E.uniqueUpToIso E', h, fun e he => Iso.ext (E'.homEquiv.injective ?_)⟩
  rw [← Category.id_comp e.hom, ← Category.id_comp (E.uniqueUpToIso E').hom, he, h]

/-- The points of the variety over a field `K` are the pairs of a family of matrices `B h`, one for
each arrow, and a flag of graded subspaces of type `ν` that is stable under them. The projection to
the space of representations keeps the matrices. -/
theorem exists_equiv_points {K : Type u} [Field K] (s : Spec (.of K) ⟶ Spec (.of k)) :
    ∃ e : {f : Spec (.of K) ⟶ flagScheme out inn k d ν //
          f ≫ flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k)) = s} ≃
        {p : (∀ h, Matrix (Fin (d (inn h))) (Fin (d (out h))) K) ×
            (∀ i, Fin (m + 1) → Submodule K (Fin (d i) → K)) //
          (∀ i, IsFlagOfType (fun r => ν r i) (p.2 i)) ∧
            ∀ r h, ∀ v ∈ p.2 (out h) r, (p.1 h).mulVec v ∈ p.2 (inn h) r},
      ∀ f, (e f).1.1 = fieldMatrix (f.1 ≫ flagMap out inn k d ν) := by
  let E := flagFamilyRepresentableBy out inn k d ν
  refine ⟨.ofBijective (fun f => ⟨(fieldMatrix (f.1 ≫ flagMap out inn k d ν),
    fun i => ((E.homEquiv f.1).1.2 i).fieldSteps), fun i => BundleFlag.isFlagOfType_fieldSteps _,
      comp_flagMap f.1 ▸ isStableFlag_iff_fieldSteps.1 (E.homEquiv f.1).2⟩) ⟨?_, ?_⟩, fun f => rfl⟩
  · intro f g hfg
    have h₁ := congrArg (fun p => p.1.1) hfg
    have h₂ := congrArg (fun p => p.1.2) hfg
    refine Subtype.ext (E.homEquiv.injective (Subtype.ext (Prod.ext ?_ (funext fun i => ?_))))
    · rw [← comp_flagMap, ← comp_flagMap]
      exact (existsUnique_fieldMatrix s _).unique ⟨by rw [Category.assoc, f.2], rfl⟩
        ⟨by rw [Category.assoc, g.2], h₁.symm⟩
    · exact BundleFlag.ext_fieldSteps (congrFun h₂ i)
  · rintro ⟨⟨B, F⟩, hF, hB⟩
    obtain ⟨x, ⟨hx, rfl⟩, -⟩ := existsUnique_fieldMatrix s B
    choose V hV using fun i => (hF i).exists_bundleFlag
    obtain rfl : (fun i => (V i).fieldSteps) = F := funext hV
    obtain ⟨f, rfl, rfl⟩ := exists_hom_flagScheme (isStableFlag_iff_fieldSteps.2 hB)
    exact ⟨⟨f, by rw [← Category.assoc, hx]⟩, rfl⟩

/-- Let every quotient of the flags be concentrated at one vertex: the quotient with number `r` has
the dimension `a r` at the vertex `s r` and vanishes at the others. The points over `K` are then the
pairs of a representation and a chain of graded subspaces with such quotients, each of them stable
under the representation. -/
theorem exists_equiv_points_single [DecidableEq I] (s : Fin m → I) (a : Fin m → ℕ) {K : Type u}
    [Field K] (x : Spec (.of K) ⟶ Spec (.of k)) :
    ∃ e : {f : Spec (.of K) ⟶ flagScheme out inn k d (fun r => Pi.single (s r) (a r)) //
          f ≫ flagMap out inn k d _ ≫ (repSpace out inn k d ↘ Spec (.of k)) = x} ≃
        {p : (∀ h, Matrix (Fin (d (inn h))) (Fin (d (out h))) K) ×
            (Fin (m + 1) → ∀ i, Submodule K (Fin (d i) → K)) //
          (p.2 0 = ⊤ ∧ p.2 (Fin.last m) = ⊥ ∧
            ∀ r : Fin m, p.2 r.succ ≤ p.2 r.castSucc ∧
              (∀ i, i ≠ s r → p.2 r.succ i = p.2 r.castSucc i) ∧
              Module.finrank K (p.2 r.castSucc (s r)) =
                Module.finrank K (p.2 r.succ (s r)) + a r) ∧
            ∀ r h, ∀ v ∈ p.2 r (out h), (p.1 h).mulVec v ∈ p.2 r (inn h)},
      ∀ f, (e f).1.1 = fieldMatrix (f.1 ≫ flagMap out inn k d _) := by
  obtain ⟨e, he⟩ := exists_equiv_points out inn k d (fun r => Pi.single (s r) (a r)) x
  exact ⟨e.trans (((Equiv.refl _).prodCongr (Equiv.piComm _)).subtypeEquiv fun p =>
    and_congr_left fun _ => forall_isFlagOfType_single_iff), he⟩

/-- A representation over a field lies in the image of the variety if and only if its matrices
preserve a flag of graded subspaces of type `ν`. -/
theorem exists_comp_flagMap_iff {K : Type u} [Field K] (x : Spec (.of K) ⟶ repSpace out inn k d) :
    (∃ f, f ≫ flagMap out inn k d ν = x) ↔
      ∃ F : ∀ i, Fin (m + 1) → Submodule K (Fin (d i) → K),
        (∀ i, IsFlagOfType (fun r => ν r i) (F i)) ∧
          ∀ r h, ∀ v ∈ F (out h) r, (fieldMatrix x h).mulVec v ∈ F (inn h) r := by
  rw [← exists_isStableFlag_iff]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨_, comp_flagMap f ▸ ((flagFamilyRepresentableBy out inn k d ν).homEquiv f).2⟩
  · rintro ⟨V, hV⟩
    obtain ⟨f, hf, -⟩ := exists_hom_flagScheme hV
    exact ⟨f, hf⟩

/-- Take one arrow between two vertices and a line at each of them. There are two types of complete
flags. If the middle step is the line at the end of the arrow, every representation preserves it. If
it is the line at the start, only the representation zero does. -/
theorem exists_comp_flagMap_oneArrow {k K : Type} [Field k] [Field K]
    (x : Spec (.of K) ⟶ repSpace (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) k fun _ => 1) :
    (∃ f, f ≫ flagMap (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) k (fun _ => 1)
      ![Pi.single 0 1, Pi.single 1 1] = x) ∧
    ((∃ f, f ≫ flagMap (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) k (fun _ => 1)
      ![Pi.single 1 1, Pi.single 0 1] = x) ↔ fieldMatrix x () = 0) := by
  simp only [exists_comp_flagMap_iff]
  refine ⟨⟨![![⊤, ⊥, ⊥], ![⊤, ⊤, ⊥]], Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩, ?_,
    fun h => ⟨![![⊤, ⊤, ⊥], ![⊤, ⊥, ⊥]], Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩⟩
  · exact (isFlagOfType_line rfl).2 (by simp)
  · exact (isFlagOfType_line rfl).2 (by simp)
  · intro r h v hv
    fin_cases r <;> simp_all
  · rintro ⟨F, hF, hx⟩
    have h₀ := ((isFlagOfType_line rfl).1 (hF 0)).2.1
    have h₁ := ((isFlagOfType_line rfl).1 (hF 1)).2.1
    have h : ∀ v, (fieldMatrix x ()).mulVec v = 0 := by
      simpa [h₀, h₁] using hx 1 ()
    exact Matrix.ext_of_mulVec_single fun i => (h _).trans (Matrix.zero_mulVec _).symm
  · exact (isFlagOfType_line rfl).2 (by simp)
  · exact (isFlagOfType_line rfl).2 (by simp)
  · intro r _ v hv
    fin_cases r <;> simp_all

/-- For a flag with a single quotient the projection is an isomorphism. -/
theorem isIso_of_single (ν : Fin 1 → I → ℕ) (h : ν 0 = d) : IsIso (flagMap out inn k d ν) :=
  isIso_flagMap out inn k d ν h

/-- There are representations with a flag of type `ν` that they stabilise exactly when the members
of `ν` add up to the dimension vector. -/
theorem nonempty_iff : Nonempty (flagScheme out inn k d ν) ↔ ∀ i, ∑ r, ν r i = d i :=
  nonempty_flagScheme_iff out inn k d ν

/-- The variety is smooth over `k`. Its dimension is that of the partial flag varieties at the
vertices plus that of the spaces of matrices that preserve a given flag. -/
theorem smooth_of_dimension [Fintype I] [Fintype Ω] :
    SmoothOfRelativeDimension
      ((∑ i, ∑ r, ∑ s, if r < s then ν r i * ν s i else 0) +
        ∑ h, ∑ r, ∑ s, if s ≤ r then ν r (inn h) * ν s (out h) else 0)
      (flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k))) :=
  card_chartIndex out inn ν ▸ smoothOfRelativeDimension_flagScheme out inn k d ν

/-- The variety is irreducible. -/
theorem irreducibleSpace [Infinite k] (h : ∀ i, ∑ r, ν r i = d i) :
    IrreducibleSpace (flagScheme out inn k d ν) :=
  irreducibleSpace_flagScheme out inn k h

/-- The projection is equivariant: every family `g` of automorphisms of the spaces at the vertices
acts on the variety, and over the automorphism of the space of representations that replaces each
matrix `B h` by `g (inn h) * B h * (g (out h))⁻¹`. -/
theorem exists_equivariant (g : ∀ i, GL (Fin (d i)) k) :
    ∃ (α : flagScheme out inn k d ν ≅ flagScheme out inn k d ν)
      (β : repSpace out inn k d ≅ repSpace out inn k d),
      α.hom ≫ flagMap out inn k d ν = flagMap out inn k d ν ≫ β.hom ∧
      ∀ {K : Type u} [Field K] [Algebra k K] (x : Spec (.of K) ⟶ repSpace out inn k d),
        x ≫ (repSpace out inn k d ↘ Spec (.of k)) =
          Spec.map (CommRingCat.ofHom (algebraMap k K)) →
        ∀ h, fieldMatrix (x ≫ β.hom) h = (g (inn h)).1.map (algebraMap k K) * fieldMatrix x h *
          (g (out h))⁻¹.1.map (algebraMap k K) := by
  obtain ⟨α, hα⟩ := exists_iso_comp_flagMap (ν := ν) g
  exact ⟨α, repConjIso g, hα, fun x hx => fieldMatrix_comp_repConj g hx⟩

/-- The projection to the space of representations is proper. -/
theorem isProper [Finite Ω] : IsProper (flagMap out inn k d ν) :=
  isProper_flagMap out inn k d ν

end ComparisonTheorems.GeometricCanonicalBasis.FlagSchemeSanity
