import Canon.Lemmas.Bordism.Higher.EmbeddedRealisation
import Canon.Lemmas.FurtherNotions.BordismComparison.SourceFibre

/-!
# Every bordism is a slab between fixed copies of its ends

A closed manifold `M` has a low and a high copy among the objects of the bordisms cut along one
direction: an embedding of `M` in `ℝ^∞` times a short interval about `0` or about `4`. Every bordism
from `M` to `N` is the slab of an arrow from the low copy of `M` to the high copy of `N`. So a
functor on the category of bordisms is determined by its composite with the functor that reads off
fibres and slabs.

## Main definitions

* `HigherBord.OneBord.IsStraight`: an object that is a subset of `ℝ^∞` times a short interval.

## Main results

* `HigherBord.exists_copies`: the low and the high copies, and the arrows between them.
* `HigherBord.SendsToEmbeddedCopies.nonempty_iso`,
  `HigherBord.FactorsThroughFibres.nonempty_iso`: functors on the category of bordisms that undo the
  reading off of fibres and slabs are isomorphic.
-/

open CategoryTheory Opposite Simplicial HigherCat Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

open FurtherNotions.BordismComparison
open Unoriented.BordismB (ClosedManifold)

variable {k : ℕ}

/-- The object `p` is the subset `S` of `ℝ^∞` times the open interval of radius `1 / 4` around the
height `c`. -/
def OneBord.IsStraight (p : ((OneBord k).zeroSlice _⦋0⦌) _⦋0⦌) (S : Set (ℕ → ℝ)) (c : ℝ) : Prop :=
  (∀ s, (PBordGamma.intervals p 0).a 0 s = c - 1 / 4 ∧
      (PBordGamma.intervals p 0).b 0 s = c + 1 / 4) ∧
    PBordGamma.total p 0 = {z | z.1 ∈ S ∧ c - 1 / 4 < z.2.1 0 ∧ z.2.1 0 < c + 1 / 4}

/-- A straight object is determined by its subset and its height. -/
theorem OneBord.IsStraight.unique {p p' : ((OneBord k).zeroSlice _⦋0⦌) _⦋0⦌} {S : Set (ℕ → ℝ)}
    {c : ℝ} (h : IsStraight p S c) (h' : IsStraight p' S c) : p = p' := by
  have h0 : PBordGamma.intervals p 0 = PBordGamma.intervals p' 0 := by
    refine IntSimplex.ext (funext fun (j : Fin 1) => funext fun s => ?_)
      (funext fun (j : Fin 1) => funext fun s => ?_) <;> rw [Subsingleton.elim j 0]
    · exact (h.1 s).1.trans (h'.1 s).1.symm
    · exact (h.1 s).2.trans (h'.1 s).2.symm
  refine PBordGamma.ext (funext (Fin.cases h0 fun i => i.elim0)) (funext fun β => ?_)
  rw [Subsingleton.elim β 0]
  exact h.2.trans h'.2.symm

/-- Every bordism is the slab of an arrow between straight objects at two heights four apart, with
its ends in prescribed places of one `ℝ^r`. -/
theorem exists_arrow_of_embeddings {r : ℕ} {M N : ClosedManifold k} (W : Unoriented.BordismB M N)
    {e : M.carrier → Fin r → ℝ} (he : ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ e) (hei : Injective e)
    (hed : ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e x))
    {e' : N.carrier → Fin r → ℝ} (he' : ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ e')
    (hei' : Injective e') (hed' : ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e' x))
    {c c' : ℝ} (hc : c + 4 ≤ c') :
    ∃ a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌,
      OneBord.IsStraight (edgeSource _ a) (range fun x => extendZero r (e x)) c ∧
      OneBord.IsStraight (edgeTarget _ a) (range fun x => extendZero r (e' x)) c' ∧
      ∃ J : W.carrier → TotalInf 1 0, PBordGamma.IsEmbeddedBordism a 0 (PBordGamma.midpoint a 0 0)
          (PBordGamma.midpoint a 0 (Fin.last _)) W J ∧
        (∀ x, J (W.inEnd x) = (extendZero r (e x), fun _ => c, ExtSimplex.vertex 0)) ∧
        ∀ y, J (W.outEnd y) = (extendZero r (e' y), fun _ => c', ExtSimplex.vertex 0) := by
  have key : ∀ K : Fin (1 + 0) → SimplexCategory, (fun _ => ⦋1⦌) = K →
      ∃ q : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
        (∃ J : W.carrier → TotalInf (1 + 0) 0, PBordGamma.IsEmbeddedBordism (k := k) q
            (Fin.addNat 0 0) (PBordGamma.midpoint q (Fin.addNat 0 0) 0)
            (PBordGamma.midpoint q (Fin.addNat 0 0) (Fin.last _)) W J ∧
          (∀ x, J (W.inEnd x) = Total.toInf (e x, fun _ => c, ExtSimplex.vertex 0)) ∧
          ∀ y, J (W.outEnd y) = Total.toInf (e' y, fun _ => c', ExtSimplex.vertex 0)) ∧
        (∀ s, (PBordGamma.intervals q (Fin.addNat 0 0)).a 0 s = c - 1 / 4 ∧
          (PBordGamma.intervals q (Fin.addNat 0 0)).b 0 s = c + 1 / 4 ∧
          (PBordGamma.intervals q (Fin.addNat 0 0)).a (Fin.last _) s = c' - 1 / 4 ∧
          (PBordGamma.intervals q (Fin.addNat 0 0)).b (Fin.last _) s = c' + 1 / 4) ∧
        (∀ z : TotalInf (1 + 0) 0,
          (z ∈ PBordGamma.total q 0 ∧ z.2.1 (Fin.addNat 0 0) < c + 1 / 4) ↔
            (∃ x, z.1 = extendZero r (e x)) ∧
              c - 1 / 4 < z.2.1 (Fin.addNat 0 0) ∧ z.2.1 (Fin.addNat 0 0) < c + 1 / 4) ∧
        ∀ z : TotalInf (1 + 0) 0,
          (z ∈ PBordGamma.total q 0 ∧ c' - 1 / 4 < z.2.1 (Fin.addNat 0 0)) ↔
            (∃ y, z.1 = extendZero r (e' y)) ∧
              c' - 1 / 4 < z.2.1 (Fin.addNat 0 0) ∧ z.2.1 (Fin.addNat 0 0) < c' + 1 / 4 := by
    rintro _ rfl
    obtain ⟨q, hJ, hI, h⟩ :=
      exists_isEmbeddedBordism_of_embeddings W he hei hed he' hei' hed' hc
    exact ⟨q, hJ, fun s => by rw [hI]; exact ⟨rfl, rfl, rfl, rfl⟩, h⟩
  obtain ⟨a, ⟨J, hJ, hin, hout⟩, hI, hlow, hhigh⟩ := key ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
    (funext fun i => Fin.cases rfl (fun j => j.elim0) i)
  refine ⟨a, ⟨fun s => ⟨(hI s).1, (hI s).2.1⟩, Set.ext fun z => ?_⟩,
    ⟨fun s => ⟨(hI s).2.2.1, (hI s).2.2.2⟩, Set.ext fun z => ?_⟩, J, hJ, hin, hout⟩
  · have h := hI z.2.2
    have h1 : z ∈ PBordGamma.total (edgeSource (OneBord k).zeroSlice a) 0 ↔
        z ∈ PBordGamma.total a 0 ∧ z.2.1 (Fin.addNat 0 0) < c + 1 / 4 := by
      refine ⟨fun hz => ⟨hz.1, (hz.2 0).2.trans_eq h.2.1⟩, fun hz => ⟨hz.1, fun i => ?_⟩⟩
      rw [Subsingleton.elim i 0]
      exact ⟨h.1.trans_lt ((hlow z).1 hz).2.1, hz.2.trans_eq h.2.1.symm⟩
    exact (h1.trans (hlow z)).trans (and_congr_left fun _ => exists_congr fun x => eq_comm)
  · have h := hI z.2.2
    have h1 : z ∈ PBordGamma.total (edgeTarget (OneBord k).zeroSlice a) 0 ↔
        z ∈ PBordGamma.total a 0 ∧ c' - 1 / 4 < z.2.1 (Fin.addNat 0 0) := by
      refine ⟨fun hz => ⟨hz.1, h.2.2.1.symm.trans_lt (hz.2 0).1⟩, fun hz => ⟨hz.1, fun i => ?_⟩⟩
      rw [Subsingleton.elim i 0]
      exact ⟨h.2.2.1.trans_lt hz.2, ((hhigh z).1 hz).2.2.trans_eq h.2.2.2.symm⟩
    exact (h1.trans (hhigh z)).trans (and_congr_left fun _ => exists_congr fun x => eq_comm)

/-- An injective immersion in a vector space, followed by an injective linear map. -/
theorem injective_immersion_comp {M : ClosedManifold k} {V V' : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {L : V →L[ℝ] V'} (hL : Injective L)
    {e : M.carrier → V} (he : ContMDiff (𝓡 k) 𝓘(ℝ, V) ∞ e ∧ Injective e ∧
      ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, V) e x)) :
    ContMDiff (𝓡 k) 𝓘(ℝ, V') ∞ (L ∘ e) ∧ Injective (L ∘ e) ∧
      ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, V') (L ∘ e) x) := by
  refine ⟨L.contMDiff.comp he.1, hL.comp he.2.1, fun x => ?_⟩
  rw [(L.hasMFDerivAt.comp x ((he.1 x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
  exact hL.comp (he.2.2 x)

/-- **Every bordism is a slab between fixed copies of its ends.**  Every closed manifold `M` has a
low copy `x M` and a high copy `y M` among the objects of the bordisms cut along one direction, such
that every morphism from `M` to `N` is the class of the slab of an arrow from `x M` to `y N`. -/
theorem exists_copies (k : ℕ) :
    ∃ (x y : ClosedManifold k → (OneBord k).Obj)
      (i j : ∀ M : ClosedManifold k, M.carrier → TotalInf 1 0),
      (∀ M, PBordGamma.IsEmbeddedClosedManifold (l := 0) (x M) M (i M)) ∧
      (∀ M, PBordGamma.IsEmbeddedClosedManifold (l := 0) (y M) M (j M)) ∧
      ∀ (M N : ClosedManifold k) (f : M ⟶ N), ∃ a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌,
        edgeSource _ a = NUpleSimplicialSpace.objZero _ (x M) ∧
        edgeTarget _ a = NUpleSimplicialSpace.objZero _ (y N) ∧
        OneBord.IsSlabClass a (i M) (j N) f := by
  have hM : ∀ M : ClosedManifold k, ∃ (r : ℕ) (e : M.carrier → Fin r → ℝ),
      ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ e ∧ Injective e ∧
        ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e x) := fun M => by
    obtain ⟨r, e, he, hei, hed⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 k)
      (M := M.carrier)
    exact ⟨r, _, injective_immersion_comp
      (L := (EuclideanSpace.equiv (Fin r) ℝ : EuclideanSpace ℝ (Fin r) →L[ℝ] Fin r → ℝ))
      (EuclideanSpace.equiv (Fin r) ℝ).injective ⟨he, hei.injective, hed⟩⟩
  choose r e he using hM
  let i (c : ℝ) (M : ClosedManifold k) (x : M.carrier) : TotalInf 1 0 :=
    (extendZero (r M) (e M x), fun _ => c, ExtSimplex.vertex 0)
  have key : ∀ {M N : ClosedManifold k} (f : M ⟶ N), ∃ a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌,
      OneBord.IsStraight (edgeSource _ a) (range fun x => extendZero (r M) (e M x)) 0 ∧
      OneBord.IsStraight (edgeTarget _ a) (range fun x => extendZero (r N) (e N x)) 4 ∧
      ∃ (W : Unoriented.BordismB M N) (J : W.carrier → TotalInf 1 0),
        PBordGamma.IsEmbeddedBordism a 0 (PBordGamma.midpoint a 0 0)
          (PBordGamma.midpoint a 0 (Fin.last _)) W J ∧
        J ∘ W.inEnd = i 0 M ∧ J ∘ W.outEnd = i 4 N ∧ f = Unoriented.BordismB.Hom.mk W := by
    intro M N f
    obtain ⟨W, rfl⟩ := Unoriented.BordismB.Hom.exists_rep f
    have hp : ∀ {P : ClosedManifold k}, r P ≤ max (r M) (r N) →
        Injective (padCLM (r P) (max (r M) (r N))) := fun h v w hvw =>
      extendZero_injective _ (by rw [← extendZero_padCLM h, hvw, extendZero_padCLM h])
    have h1 := injective_immersion_comp (hp (le_max_left _ _)) (he M)
    have h2 := injective_immersion_comp (hp (le_max_right _ _)) (he N)
    obtain ⟨a, hs, ht, J, hJ, hin, hout⟩ := exists_arrow_of_embeddings W h1.1 h1.2.1 h1.2.2 h2.1
      h2.2.1 h2.2.2 (show (0 : ℝ) + 4 ≤ 4 by norm_num)
    simp only [comp_apply, extendZero_padCLM (le_max_left _ _),
      extendZero_padCLM (le_max_right _ _)] at hs ht hin hout
    exact ⟨a, hs, ht, W, J, hJ, funext hin, funext hout, rfl⟩
  choose a hs ht W J hJ hin hout hW using fun M : ClosedManifold k => key (𝟙 M)
  have hx : ∀ M, edgeSource _ (a M) = NUpleSimplicialSpace.objZero _ (OneBord.source (a M)) :=
    fun M => (OneBord.objZero_endObj _).symm
  have hy : ∀ M, edgeTarget _ (a M) = NUpleSimplicialSpace.objZero _ (OneBord.target (a M)) :=
    fun M => (OneBord.objZero_endObj _).symm
  refine ⟨fun M => OneBord.source (a M), fun M => OneBord.target (a M), i 0, i 4, fun M => ?_,
    fun M => ?_, fun M N f => ?_⟩
  · exact hin M ▸ isEmbeddedClosedManifold_inEnd (l := 0) (hJ M)
      (total_source_inter_midpoint (l := 0) (hx M))
  · exact hout M ▸ isEmbeddedClosedManifold_outEnd (l := 0) (hJ M)
      (total_target_inter_midpoint (l := 0) (hy M))
  · obtain ⟨b, hs', ht', V, K, hK, hin', hout', hf⟩ := key f
    refine ⟨b, (hs'.unique (hs M)).trans (hx M), (ht'.unique (ht N)).trans (hy N), fun _ =>
      ⟨V, K, hK, hin', hout', hf⟩, fun h => absurd h hK.1.1.ne⟩

variable {C : Type*} [Category C] {E E' : ClosedManifold k ⥤ C} {H : hoCat (OneBord k) ⥤ C}

/-- A functor that sends closed manifolds and bordisms to their embedded copies is unique, up to
isomorphism. -/
theorem SendsToEmbeddedCopies.nonempty_iso (h : SendsToEmbeddedCopies k 0 E H)
    (h' : SendsToEmbeddedCopies k 0 E' H) : Nonempty (E ≅ E') := by
  obtain ⟨x, y, i, j, hi, hj, ha⟩ := exists_copies k
  obtain ⟨η, hη⟩ := h
  obtain ⟨η', hη'⟩ := h'
  have key : ∀ {M N : ClosedManifold k} (f : M ⟶ N),
      E.map f ≫ (η N (y N) (j N) (hj N)).hom ≫ (η' N (y N) (j N) (hj N)).inv =
        (η M (x M) (i M) (hi M)).hom ≫ (η' M (x M) (i M) (hi M)).inv ≫ E'.map f := by
    intro M N f
    obtain ⟨a, hs, ht, hf⟩ := ha M N f
    have h1 := hη M N f _ _ a hs ht _ _ (hi M) (hj N) hf
    have h2 := hη' M N f _ _ a hs ht _ _ (hi M) (hj N) hf
    rw [← Category.assoc, h1, Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, h2, Iso.inv_hom_id_assoc]
  refine ⟨NatIso.ofComponents (fun M => η M (x M) (i M) (hi M) ≪≫ (η' M (x M) (i M) (hi M)).symm)
    fun {M N} f => ?_⟩
  have h1 := key (𝟙 N)
  rw [E.map_id, E'.map_id, Category.id_comp, Category.comp_id] at h1
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← h1, key f, Category.assoc]

/-- **A functor that undoes the reading off of fibres and slabs is unique**, up to isomorphism. -/
theorem FactorsThroughFibres.nonempty_iso (h : FactorsThroughFibres k E H)
    (h' : FactorsThroughFibres k E' H) : Nonempty (E ≅ E') := by
  obtain ⟨F, hF, ⟨α⟩⟩ := h
  obtain ⟨F', hF', ⟨α'⟩⟩ := h'
  exact (hF.sendsToEmbeddedCopies α).nonempty_iso (hF'.sendsToEmbeddedCopies α')

end HigherBord
