import Canon.Bordism.Higher.Gamma
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.HigherCat.LoopingComponentwise
import Canon.Lemmas.HigherCat.LoopingEmptyBoundary

/-!
# Tuples of bordisms with empty boundary

A tuple of bordisms has empty boundary in the first `k` directions exactly when none of its
points lies over one of the intervals in those directions. This property is decided at any
vertex of the parameter, so the tuples with empty boundary form a full componentwise inclusion
in every value of the `Γ`-object of bordisms.

## Main results

* `HigherBord.PBordGamma.hasEmptyBoundary_iff`: the description by points.
* `HigherBord.PBordGamma.isComponentwiseMono_emptyBoundaryIncl`: the componentwise inclusions.
* `HigherCat.isFull_emptyBoundaryIncl`: the inclusion of cells with empty boundary is full.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherCat

universe u

variable {n k : ℕ}

/-- A cell whose faces in the first `k` directions have empty boundary has empty boundary. -/
theorem isFull_emptyBoundaryIncl (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (m : SegalGamma) :
    NUpleSimplicialSpace.IsFull k ((emptyBoundaryIncl k A).app m) := by
  intro K q c hc
  refine ⟨⟨c, fun M' φ i hi hφ => ?_⟩, rfl⟩
  have h : ∀ a : Fin (n + k), ∃ (N : SimplexCategory) (ψ : M'.unop a ⟶ N)
      (φ' : N ⟶ NUpleSimplicialSpace.loopIndex k K a), φ.unop a = ψ ≫ φ' ∧
        (a = i → (∀ x y, φ'.toOrderHom x = φ'.toOrderHom y) ∧
          ∀ x y, ψ.toOrderHom x = ψ.toOrderHom y) := by
    intro a
    by_cases ha : a = i
    · subst ha
      refine ⟨⦋0⦌, SimplexCategory.const _ _ 0,
        SimplexCategory.const _ _ ((φ.unop a).toOrderHom 0), ?_, fun _ =>
          ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => hφ x 0))
    · exact ⟨M'.unop a, 𝟙 _, φ.unop a, (Category.id_comp _).symm, fun h => absurd h ha⟩
  choose N ψ φ' hψ hN using h
  obtain ⟨⟨p, hp⟩, hpc⟩ := hc N φ' i hi (hN i rfl).1
  have hpc' : p = ((A.obj m).map (Quiver.Hom.op φ')).app (op q) c := hpc
  subst hpc'
  have e : φ = Quiver.Hom.op φ' ≫ Quiver.Hom.op ψ :=
    Quiver.Hom.unop_inj (funext fun a => hψ a)
  rw [e, Functor.map_comp]
  exact hp M' (Quiver.Hom.op ψ) i hi (hN i rfl).2

end HigherCat

namespace HigherBord.PBordGamma

variable {N n k m : ℕ} {M : (Fin (n + k) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- Forgetting the entries of a tuple keeps the intervals. -/
theorem intervals_noEntries (p : (((PBordGamma N (n + k)).obj m).obj M).obj L) :
    intervals (((noEntries (PBordGamma N (n + k)) m).app M).app L p) = intervals p :=
  rfl

/-- Forgetting the entries of a tuple empties them. -/
theorem total_noEntries (p : (((PBordGamma N (n + k)).obj m).obj M).obj L) (β : Fin m) :
    total (((noEntries (PBordGamma N (n + k)) m).app M).app L p) β = ∅ :=
  Set.iUnion_eq_empty.2 fun b : Fin 0 => b.elim0

/-- A tuple has empty boundary exactly when no point of it lies over an interval in one of the
first `k` directions. -/
theorem hasEmptyBoundary_iff (p : (((PBordGamma N (n + k)).obj m).obj M).obj L) :
    HasEmptyBoundary k (PBordGamma N (n + k)) m M L p ↔
      ∀ i : Fin (n + k), (i : ℕ) < k → ∀ (j : Fin ((M.unop i).len + 1)) (β : Fin m),
        ∀ x ∈ total p β, ¬((intervals p i).a j x.2.2 < x.2.1 i ∧
          x.2.1 i < (intervals p i).b j x.2.2) := by
  constructor
  · intro h i hi j β x hx hj
    have hg : ∀ a : Fin (n + k), ∃ (M' : SimplexCategory) (g : M' ⟶ M.unop a),
        ((intervals p a).reindex g.toOrderHom).a 0 x.2.2 < x.2.1 a ∧
        x.2.1 a < ((intervals p a).reindex g.toOrderHom).b (Fin.last _) x.2.2 ∧
        (a = i → ∀ y z, g.toOrderHom y = g.toOrderHom z) := by
      intro a
      by_cases ha : a = i
      · subst ha
        exact ⟨⦋0⦌, SimplexCategory.const _ _ j, hj.1, hj.2, fun _ _ _ => rfl⟩
      · obtain ⟨σ, hI, hM⟩ := p.2.1.choose_spec β
        have hx' : x ∈ Total.toInf '' σ.M := hM ▸ hx
        obtain ⟨y, hy, rfl⟩ := hx'
        have hy' := σ.subset_box y hy a
        rw [hI] at hy'
        exact ⟨M.unop a, 𝟙 _, hy'.1, hy'.2, fun h => absurd h ha⟩
    choose M' g ha hb hc using hg
    have hmem : x ∈ total (((((PBordGamma N (n + k)).obj m)).map
        (Quiver.Hom.op g : M ⟶ op M')).app L p) β := ⟨hx, fun a => ⟨ha a, hb a⟩⟩
    rw [← h (op M') (Quiver.Hom.op g) i hi (hc i rfl), total_noEntries] at hmem
    exact hmem
  · intro h M' φ i hi hφ
    refine PBordGamma.ext (intervals_noEntries _) (funext fun β => ?_)
    rw [total_noEntries]
    refine (Set.eq_empty_iff_forall_notMem.2 ?_).symm
    rintro x ⟨hx, hbox⟩
    refine h i hi ((φ.unop i).toOrderHom 0) β x hx ⟨(hbox i).1, ?_⟩
    have h2 := (hbox i).2
    change x.2.1 i < (intervals p i).b ((φ.unop i).toOrderHom (Fin.last _)) x.2.2 at h2
    rwa [hφ (Fin.last _) 0] at h2

/-- A tuple has empty boundary as soon as one of its pullbacks along maps of vertex sets has. -/
theorem hasEmptyBoundary_of_map {L' : SimplexCategoryᵒᵖ}
    (p : (((PBordGamma N (n + k)).obj m).obj M).obj L) (v : L ⟶ L')
    (hv : HasEmptyBoundary k (PBordGamma N (n + k)) m M L'
      ((((PBordGamma N (n + k)).obj m).obj M).map v p)) :
    HasEmptyBoundary k (PBordGamma N (n + k)) m M L p := by
  rw [hasEmptyBoundary_iff] at hv ⊢
  intro i hi
  induction i using WellFounded.induction (wellFounded_lt (α := Fin (n + k))) with
  | _ i ih =>
    intro j β x hx hj
    obtain ⟨σ, hI, hM⟩ := p.2.1.choose_spec β
    obtain ⟨y, hy, rfl⟩ : x ∈ Total.toInf '' σ.M := hM ▸ hx
    have hg : ∀ a : Fin (n + k), ∃ (ka : ℕ) (g : Fin (ka + 1) →o Fin ((M.unop a).len + 1)),
        (a = i → ka = 0 ∧ ∀ z, (g z : ℕ) = j) ∧
        (a ≠ i → g 0 = 0 ∧ g (Fin.last ka) = Fin.last _) := by
      intro a
      by_cases ha : a = i
      · subst ha
        exact ⟨0, ⟨fun _ => j, fun _ _ _ => le_rfl⟩, fun _ => ⟨rfl, fun _ => rfl⟩,
          fun h => absurd rfl h⟩
      · exact ⟨_, OrderHom.id, fun h => absurd h ha, fun _ => ⟨rfl, rfl⟩⟩
    choose ka g hgi hga using hg
    have hgj : ∀ z, g i z = j := fun z => Fin.ext ((hgi i rfl).2 z)
    have hτ : y ∈ (σ.reindex g).M := by
      refine ⟨hy, fun a => ?_⟩
      by_cases ha : a = i
      · subst ha
        change (σ.I a).a (g a 0) _ < _ ∧ _ < (σ.I a).b (g a (Fin.last _)) _
        rw [hgj, hgj, hI]
        exact hj
      · obtain ⟨h0, h1⟩ := hga a ha
        change (σ.I a).a (g a 0) _ < _ ∧ _ < (σ.I a).b (g a (Fin.last _)) _
        rw [h0, h1]
        exact σ.subset_box y hy a
    refine Set.eq_empty_iff_forall_notMem.1
      ((σ.reindex g).eq_empty_of_spatial_eq_empty i ?_ ?_ v.unop.toOrderHom ?_) y hτ
    · intro z hz
      have hb := (σ.reindex g).subset_box z hz i
      rw [show Fin.last (ka i) = 0 from Fin.ext (by simp [(hgi i rfl).1])] at hb
      exact ⟨0, hb.1.le, hb.2.le⟩
    · rintro z ⟨hz, -⟩ a ha
      obtain ⟨h0, h1⟩ := hga a ha.ne
      change (σ.I a).b (g a 0) _ ≤ _ ∧ _ ≤ (σ.I a).a (g a (Fin.last _)) _
      rw [h0, h1, hI]
      have hbox := σ.subset_box z hz a
      rw [hI] at hbox
      have hz' : Total.toInf z ∈ total p β := hM.subset (Set.mem_image_of_mem _ hz)
      have hlt : (a : ℕ) < k := lt_trans ha hi
      exact ⟨not_lt.1 fun h => ih a ha hlt 0 β _ hz' ⟨hbox.1, h⟩,
        not_lt.1 fun h => ih a ha hlt (Fin.last _) β _ hz' ⟨h, hbox.2⟩⟩
    · refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
      refine hv i hi j β (Total.toInf z) (show TotalInf.map v.unop.toOrderHom (Total.toInf z) ∈
        total p β from hM.subset ⟨_, hz.1, rfl⟩) ?_
      have h2 := hz.2 i
      change (σ.I i).a (g i 0) _ < _ ∧ _ < (σ.I i).b (g i (Fin.last _)) _ at h2
      rw [hgj, hgj, hI] at h2
      exact h2

/-- The tuples with empty boundary form a componentwise inclusion in the tuples. -/
theorem isComponentwiseMono_emptyBoundaryIncl (N : ℕ) (m : SegalGamma)
    (M : (Fin (n + k) → SimplexCategory)ᵒᵖ) :
    IsComponentwiseMono (((emptyBoundaryIncl k (PBordGamma N (n + k))).app m).app M) :=
  ⟨fun _ _ _ h => Subtype.ext h, fun _ s v ⟨⟨_, hw⟩, e⟩ =>
    ⟨⟨s, hasEmptyBoundary_of_map s v.op (e ▸ hw)⟩, rfl⟩⟩

end HigherBord.PBordGamma
