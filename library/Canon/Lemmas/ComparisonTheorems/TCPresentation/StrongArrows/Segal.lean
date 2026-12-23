/-
The symmetric monoidal infinity-category of strong maps.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.CoCartesian
import Canon.Lemmas.ChainFactorization.Powers.Segal

/-!
# The symmetric monoidal infinity-category of strong maps

Let `d : A ⟶ B` be a monomorphism between symmetric monoidal infinity-categories that keeps
coCartesian edges.  Then the strong maps from `K` to `B` form a symmetric monoidal
infinity-category: the tensor product is taken at every point of `K`.

## Main results

* `InfinityCat.strongMaps.isStablyExtendable_proj`
* `InfinityCat.strongMaps.isSymmetricMonoidal_proj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.strongMaps

variable {A B N K X : SSet.{u}} {d : A ⟶ B} [Mono d]

/-- Marked maps extend stably to strong maps if they do so in `A` and in `B`. -/
theorem isStablyExtendable_proj [Quasicategory N] {p : B ⟶ N} (hB : IsCoCartesianFibration p)
    (hd : ∀ e, IsCoCartesianEdge (d ≫ p) e → IsCoCartesianEdge p (d.app _ e)) (v₀ : K _⦋0⦌)
    (hp : ∀ (v : K _⦋0⦌) (e : (strongMaps d p K : SSet.{u}) _⦋1⦌),
      IsCoCartesianEdge (proj d p v₀) e → IsCoCartesianEdge (d ≫ p) ((eval d p v).app _ e))
    {L : X.Subcomplex} {M : Set (X _⦋1⦌)} {w : X ⟶ N} (hLA : IsStablyExtendable (d ≫ p) L M w)
    (hLB : IsStablyExtendable p L M w) : IsStablyExtendable (proj d p v₀) L M w := by
  intro T T' f hf hfM
  choose a ha has haM using fun v => hLA T T' (f ≫ eval d p v)
    (by rw [Category.assoc, eval_comp_comp d p v v₀, hf]) fun e he => hp v _ (hfM e he)
  obtain ⟨g, hgp, -, hgv, H⟩ := exists_glue v₀ f hf a ha has
  let φ : K ⊗ (X ⊗ T) ⟶ X ⊗ (K ⊗ T) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  let ψ : X ⊗ (K ⊗ T) ⟶ K ⊗ (X ⊗ T) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  have hG : HasMarkedExtensions p ((vertices K).unionProd (L.unionProd T'))
      {e | φ.app _ e ∈ markProd M (∅ : Set ((K ⊗ T) _⦋1⦌))} (snd K (X ⊗ T) ≫ fst X T ≫ w) :=
    (hLB (K ⊗ T) ((vertices K).unionProd T')).of_inverse φ ψ (by ext <;> rfl) (by ext <;> rfl) (by
      ext Δ ⟨k, x, t⟩
      refine (Subcomplex.mem_unionProd_iff (vertices K) (L.unionProd T') _).trans ?_
      refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff L ((vertices K).unionProd T')
        (x, (k, t))).symm
      refine (or_congr (Subcomplex.mem_unionProd_iff L T' (x, t)) Iff.rfl).trans (Iff.trans ?_
        (or_congr (Subcomplex.mem_unionProd_iff (vertices K) T' (k, t)) Iff.rfl).symm)
      exact or_right_comm) (fun _ => Iff.rfl) rfl
  obtain ⟨G, hG, hGp, -⟩ := hG g hgp (by
    rintro ⟨⟨κ, m, τ⟩, he⟩ (⟨hm, ⟨⟨k, t⟩, hkt⟩⟩ | h)
    · have hκ : (SSet.const k : K ⟶ K).app _ κ = κ :=
        (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => K.map f.op k)
          (SimplexCategory.isTerminalZero.hom_ext _ _)).trans (congrArg Prod.fst hkt).symm
      refine (congrArg (IsCoCartesianEdge p) (hgv k _ ⟨_, he⟩ hκ)).mpr (hd _ (haM k _ ?_))
      exact Or.inl ⟨hm, t, congrArg Prod.snd hkt⟩
    · exact absurd h.1 (Set.notMem_empty _))
  obtain ⟨F, hF, hFs, hFa, -⟩ := H G hG hGp
  refine ⟨F, hF, hFs, fun e he => isCoCartesianEdge_proj hB hd v₀ fun v => ?_⟩
  exact (congrArg (fun h => IsCoCartesianEdge (d ≫ p) (h.app _ e)) (hFa v)).mpr (haM v e he)

/-- Marked maps to a symmetric monoidal infinity-category extend stably from the leaves of the stars
given by the `ρ^i`. -/
theorem isStablyExtendable_rhoMap {q : A ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q) (n : ℕ) :
    IsStablyExtendable q (Star.points Star.leaf) Set.univ (Star.rhoMap.{u} n) :=
  have := hq.isCoCartesianFibration.1
  let ⟨F, hF, hE⟩ := hq.exists_segal (fun i => (Star.rayEdge i).map (Star.rhoMap n))
    (Star.rhoMap_centre n) Star.rhoMap_leaf Star.rhoMap_rayEdge
  Star.isStablyExtendable_leaves hq.isCoCartesianFibration F hF hE

/-- **The strong maps form a symmetric monoidal infinity-category.** -/
theorem isSymmetricMonoidal_proj {p : B ⟶ NFin.{u}} (hA : IsSymmetricMonoidal (d ≫ p))
    (hB : IsSymmetricMonoidal p)
    (hd : ∀ e, IsCoCartesianEdge (d ≫ p) e → IsCoCartesianEdge p (d.app _ e)) (v₀ : K _⦋0⦌) :
    IsSymmetricMonoidal (proj d p v₀) :=
  have hA' := hA.isCoCartesianFibration
  have hB' := hB.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  FieldTheoryResults.DefectTriple.isSymmetricMonoidal_of_isStablyExtendable
    (isCoCartesianFibration_proj hA' hB' hd v₀) fun n =>
      isStablyExtendable_proj hB' hd v₀
        (fun v e he => (isCoCartesianEdge_proj_iff hA' hB' hd v₀ e).1 he v)
        (isStablyExtendable_rhoMap hA n) (isStablyExtendable_rhoMap hB n)

end InfinityCat.strongMaps
