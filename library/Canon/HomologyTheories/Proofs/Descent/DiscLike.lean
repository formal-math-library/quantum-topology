import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.OpenCoverColimit
import Canon.FactorizationHomology.Models.ComponentsConnected
import Canon.Lemmas.FactorizationHomology.ComponentsGluing

/-!
# The preimages of the disc-like sets of a collar-gluing as a cover

For a collar-gluing `f` of a finitary manifold `M` whose two pieces and collar are finitary, the
index category of ⊗-excision is an ordered set of open subsets of `M` with finitary subspace.
It contains every finite subset of `M` in a member, and it is closed under intersections, so
that the members above any subset of a member form a weakly contractible category.

## Main definitions

* `HomologyTheories.CollarSets n f`: the ordered set of disc-like sets with finitary preimage.
* `HomologyTheories.CollarSets.preimage`: the open subset of a member.
* `HomologyTheories.CollarSets.nerveIso`: its nerve is the nerve of the index of ⊗-excision.

## Main results

* `HomologyTheories.isDiscLike_inter`
* `HomologyTheories.isFinitaryManifold_preimage_discLike`
* `HomologyTheories.CollarSets.exists_subset_preimage`
* `HomologyTheories.CollarSets.isWeakEquivalence_above`

See more: Ayala, Francis, *Factorization homology of topological manifolds*, Lemma 3.18.
-/

universe u

open CategoryTheory Limits Simplicial Opposite Set TopologicalSpace FactorizationHomology

noncomputable section

namespace HomologyTheories

/-- The disc-like sets of ⊗-excision are the disc-like open subsets of `[-1, 1]`. -/
theorem isDiscLike_iff {U : Set ℝ} :
    IsExcisive.IsDiscLike U ↔ IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) U :=
  exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr (forall_congr' fun _ ↦ IntervalOp.isBasic_Icc_iff.symm) Iff.rfl

/-- The intersection of two disc-like sets is disc-like. -/
theorem isDiscLike_inter {U U' : Set ℝ} (h : IsExcisive.IsDiscLike U)
    (h' : IsExcisive.IsDiscLike U') : IsExcisive.IsDiscLike (U ∩ U') :=
  isDiscLike_iff.2 ((isDiscLike_iff.1 h).inter (isDiscLike_iff.1 h'))

section Finitary

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {f : C(M, ℝ)}

/-- With finitary pieces and collar the preimage of an interval of ⊗-excision is finitary: it is
a copy of one of the two pieces or of the collar. -/
theorem isFinitaryManifold_preimage_collarInterval (hf : IsCollarGluing n f)
    (h₁ : IsFinitaryManifold n (f ⁻¹' Ico (-1 : ℝ) 1))
    (h₂ : IsFinitaryManifold n (f ⁻¹' Ioc (-1 : ℝ) 1))
    (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) {I : Set ℝ}
    (hI : IsExcisive.IsCollarInterval I) : IsFinitaryManifold n (f ⁻¹' I) := by
  have flip : ∀ r : ℝ, (-f) ⁻¹' Ico (-1 : ℝ) (-r) = f ⁻¹' Ioc r 1 := fun r ↦ Set.ext fun x ↦ by
    simp only [Set.mem_preimage, mem_Ioc, mem_Ico, ContinuousMap.coe_neg, Pi.neg_apply,
      neg_le_neg_iff, neg_lt_neg_iff, and_comm]
  rcases hI with ⟨a, ha, ha', rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ | ⟨b, hb, hb', rfl⟩
  · exact h₁.of_homeomorph (hf.nonempty_homeomorph_preimage_Ico ha ha').some
  · exact h₀.of_homeomorph (hf.nonempty_homeomorph_prod_real.some.symm.trans
      (hf.nonempty_homeomorph_preimage_Ioo ha hab hb).some)
  · have e := (hf.neg.nonempty_homeomorph_preimage_Ico (a := -b) (by linarith) (by linarith)).some
    have e₁ : f ⁻¹' Ioc (-1 : ℝ) 1 = (-f) ⁻¹' Ico (-1 : ℝ) 1 := by rw [← flip, neg_neg]
    exact h₂.of_homeomorph
      ((Homeomorph.setCongr e₁).trans (e.trans (Homeomorph.setCongr (flip b))))

/-- With finitary pieces and collar the preimage of every disc-like set is finitary: its basic
intervals have disjoint open preimages that cover it. -/
theorem isFinitaryManifold_preimage_discLike [T2Space M] (hf : IsCollarGluing n f)
    (h₁ : IsFinitaryManifold n (f ⁻¹' Ico (-1 : ℝ) 1))
    (h₂ : IsFinitaryManifold n (f ⁻¹' Ioc (-1 : ℝ) 1))
    (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) {U : Set ℝ}
    (hU : IsExcisive.IsDiscLike U) : IsFinitaryManifold n (f ⁻¹' U) := by
  obtain ⟨k, I, hI, hd, rfl⟩ := hU
  refine isFinitaryManifold_of_disjoint_cover
    (fun i ↦ (Subtype.val ⁻¹' (f ⁻¹' I i) : Set (f ⁻¹' ⋃ j, I j)))
    (fun i ↦ (IsExcisive.isOpen_preimage_of_isCollarInterval hf.2.1 (hI i)).preimage
      continuous_subtype_val)
    (fun _ _ hij ↦ ((hd hij).preimage f).preimage _)
    (eq_univ_of_forall fun x ↦ ?_) fun i ↦ ?_
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (show f x.1 ∈ ⋃ j, I j from x.2)
    exact mem_iUnion.2 ⟨j, hj⟩
  exact (isFinitaryManifold_preimage_collarInterval hf h₁ h₂ h₀ (hI i)).of_homeomorph
    (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (s := f ⁻¹' I i)
      (fun x hx ↦ ⟨⟨x, mem_iUnion.2 ⟨i, hx⟩⟩, rfl⟩)).symm

end Finitary

variable (n : ℕ) {M : Mfld.{u} n} (f : C(M, ℝ))

/-- The disc-like open subsets of `[-1, 1]` with finitary preimage under `f`, as a set ordered
by inclusion. -/
abbrev CollarSets : Type (u + 1) :=
  ULift.{u + 1} {U : Set ℝ // IsExcisive.IsDiscLike U ∧ IsFinitaryManifold n (f ⁻¹' U)}

namespace CollarSets

/-- The members of the index of ⊗-excision as an ordered set. -/
def ofIndex : IsExcisive.DiscLikeIndex n f ⥤ CollarSets n f where
  obj U := ⟨U.down⟩
  map {U U'} a := homOfLE (show (⟨U.down⟩ : CollarSets n f) ≤ ⟨U'.down⟩ from a.down.down)

/-- An ordered pair of members as an arrow of the index of ⊗-excision. -/
def toIndex : CollarSets n f ⥤ IsExcisive.DiscLikeIndex n f where
  obj U := ⟨U.down⟩
  map {U U'} a := ⟨⟨(leOfHom a : U ≤ U')⟩⟩

/-- The chains of members are the chains in the index of ⊗-excision. -/
def nerveIso : nerve (IsExcisive.DiscLikeIndex n f) ≅ nerve (CollarSets n f) where
  hom := { app := fun _ ↦ ↾fun U ↦ U ⋙ ofIndex n f, naturality := fun _ _ _ ↦ rfl }
  inv := { app := fun _ ↦ ↾fun U ↦ U ⋙ toIndex n f, naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      ULift.ext _ _ (Subsingleton.elim _ _)
  inv_hom_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

variable {n f}

/-- The open subset of `M` over a member: the preimage of the disc-like set. -/
def preimage (hf : IsCollarGluing n f) (t : CollarSets n f) : Opens M :=
  ⟨f ⁻¹' t.down.1, by
    obtain ⟨k, I, hI, -, e⟩ := t.down.2.1
    rw [e, preimage_iUnion]
    exact isOpen_iUnion fun i ↦
      IsExcisive.isOpen_preimage_of_isCollarInterval hf.2.1 (hI i)⟩

/-- The open subset over a member is a finitary manifold. -/
theorem isFinitaryManifold_preimage (hf : IsCollarGluing n f) (t : CollarSets n f) :
    IsFinitaryManifold n (preimage hf t) :=
  t.down.2.2

/-- A smaller member lies in a larger one. -/
theorem preimage_mono (hf : IsCollarGluing n f) : Monotone (preimage hf) :=
  fun _ _ h _ hx ↦ h hx

variable (hf : IsCollarGluing n f) (h₁ : IsFinitaryManifold n (f ⁻¹' Ico (-1 : ℝ) 1))
  (h₂ : IsFinitaryManifold n (f ⁻¹' Ioc (-1 : ℝ) 1))
  (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ))

include hf h₁ h₂ h₀

/-- Under the hypotheses of ⊗-excision every disc-like set is a member. -/
theorem exists_down_eq {U : Set ℝ} (hU : IsExcisive.IsDiscLike U) :
    ∃ t : CollarSets n f, t.down.1 = U :=
  have : T2Space M := M.2.1
  ⟨⟨U, hU, isFinitaryManifold_preimage_discLike hf h₁ h₂ h₀ hU⟩, rfl⟩

/-- A finite set of points of `M` lies over a member: the interval without a point that avoids
its image. -/
theorem exists_subset_preimage {S : Set M} (hS : S.Finite) :
    ∃ t : CollarSets n f, S ⊆ (preimage hf t : Set M) := by
  obtain ⟨U, hU, -, -, hSU⟩ := IntervalOp.exists_isDiscLike_superset_of_finite
    (hS.image f) (fun _ ⟨x, _, e⟩ ↦ e ▸ hf.2.1 x)
  obtain ⟨t, rfl⟩ := exists_down_eq hf h₁ h₂ h₀ (isDiscLike_iff.2 hU)
  exact ⟨t, fun x hx ↦ hSU ⟨x, hx, rfl⟩⟩

/-- The members over which a given subset of a member lies form a weakly contractible
category: they are closed under intersections. -/
theorem isWeakEquivalence_above {V : Opens M} (hV : ∃ t : CollarSets n f, V ≤ preimage hf t) :
    Canon.IsWeakEquivalence (terminal.from (CategoryTheory.nerve
      (ObjectProperty.FullSubcategory fun t : CollarSets n f ↦ V ≤ preimage hf t))) := by
  obtain ⟨t₀, ht₀⟩ := hV
  choose g hg using fun t : CollarSets n f ↦
    exists_down_eq hf h₁ h₂ h₀ (isDiscLike_inter t.down.2.1 t₀.down.2.1)
  have : Quiver.IsThin (ObjectProperty.FullSubcategory fun t : CollarSets n f ↦
      V ≤ preimage hf t) :=
    fun _ _ ↦ ⟨fun _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  refine SSet.isWeakEquivalence_terminalFrom_nerve_of_choice
    (fun t ↦ ⟨g t.obj, fun x hx ↦ show f x ∈ (g t.obj).down.1 by
      rw [hg]; exact ⟨t.property hx, ht₀ hx⟩⟩) ⟨t₀, ht₀⟩
    (fun t ↦ ⟨ObjectProperty.homMk (homOfLE ((hg t.obj).trans_subset inter_subset_left))⟩)
    (fun t ↦ ⟨ObjectProperty.homMk (homOfLE ((hg t.obj).trans_subset inter_subset_right))⟩)
    fun {t t'} a ↦ ⟨ObjectProperty.homMk (homOfLE ?_)⟩
  show (g t.obj).down.1 ⊆ (g t'.obj).down.1
  rw [hg, hg]
  exact inter_subset_inter_left _ (show t.obj ≤ t'.obj from leOfHom a.hom)

end CollarSets

end HomologyTheories

end
