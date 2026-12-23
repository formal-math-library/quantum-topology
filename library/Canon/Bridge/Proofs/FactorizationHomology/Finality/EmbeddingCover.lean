/-
The embedding spaces of disjoint unions of planes are modelled by covers.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.DiskShrinking
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SingularCover
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SurfaceCover
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.OpenCoverColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalCover
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexTransport

/-!
# Embedding spaces of disjoint unions of planes and covers

Let a family of open subsets of a surface be closed under intersection and contain, in a member,
every finite set of points that lie in embedded planes.  Then the embeddings of a disjoint union
of planes with image in a member model the space of all embeddings, and the pairs of embeddings
with images in one member model the pairs: each space of embeddings into an open subset is weakly
equivalent, by shrinking, to that of embeddings sending the centres into it, and these are open
subsets whose members at a given compact part are closed under intersection.

## Main results

* `FactorizationHomology.Surface.isWeakEquivalence_snd_rangeUp`
* `FactorizationHomology.Surface.isWeakEquivalence_snd_rangeUp_pair`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Limits TopologicalSpace
open CartesianMonoidalCategory (fst snd)

universe w u

noncomputable section

namespace TopCat

variable (X Y : TopCat.{w})

/-- The singular simplices of a product are the pairs of singular simplices. -/
def toSSetProdIso : toSSet.obj (TopCat.of (X × Y)) ≅ toSSet.obj X ⊗ toSSet.obj Y where
  hom :=
    { app := fun L => ↾fun σ =>
        ((toSSetObjEquiv X L).symm (ContinuousMap.fst.comp
            (toSSetObjEquiv (TopCat.of (X × Y)) L σ)),
          (toSSetObjEquiv Y L).symm (ContinuousMap.snd.comp
            (toSSetObjEquiv (TopCat.of (X × Y)) L σ)))
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun L => ↾fun σ => (toSSetObjEquiv (TopCat.of (X × Y)) L).symm
        ((toSSetObjEquiv X L σ.1).prodMk (toSSetObjEquiv Y L σ.2))
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The pairs of simplices in two subsets are the simplices in their product. -/
theorem singPart_prod {T : SSet.{w}} (A : T _⦋0⦌ → Set X) (B : T _⦋0⦌ → Set Y) (t : T _⦋0⦌) :
    (SSet.pairFamily (fun t => singPart X (A t)) (fun t => singPart Y (B t)) t).preimage
        (toSSetProdIso X Y).hom = singPart (TopCat.of (X × Y)) (A t ×ˢ B t) :=
  Subfunctor.ext (funext fun _ => Set.ext fun _ => ⟨fun h p => ⟨h.1 p, h.2 p⟩,
    fun h => ⟨fun p => (h p).1, fun p => (h p).2⟩⟩)

end TopCat

namespace FactorizationHomology.Surface

variable {s : Bool}

/-- The embeddings sending given points into a subset. -/
def homsMapping (D : Surface.{u} s) {M : Surface.{u} s} (C : Set D) (V : Set M) :
    Set (homTop D M) :=
  {e | MapsTo (Hom.toContinuousMap e.down) C V}

variable {D M : Surface.{u} s}

theorem rangeUp_mono {V W : Set M} (h : V ⊆ W) : rangeUp D V ⊆ rangeUp D W :=
  fun _ he => he.trans h

theorem homsMapping_mono {C : Set D} {V W : Set M} (h : V ⊆ W) :
    homsMapping D C V ⊆ homsMapping D C W :=
  fun _ he => he.mono_right h

theorem rangeUp_subset_homsMapping (C : Set D) (V : Set M) :
    rangeUp D V ⊆ homsMapping D C V :=
  fun _ he x _ => he (mem_range_self x)

theorem isOpen_homsMapping {C : Set D} (hC : C.Finite) {V : Set M} (hV : IsOpen V) :
    IsOpen (homsMapping D C V) := by
  have h : homsMapping D C V =
      ⋂ x ∈ C, (fun e : homTop D M => Hom.toContinuousMap e.down x) ⁻¹' V := by
    ext e
    simp [homsMapping, MapsTo]
  rw [h]
  exact hC.isOpen_biInter fun x _ => hV.preimage
    ((continuous_eval_const x).comp
      ((continuous_hom_toContinuousMap D M).comp continuous_uliftDown))

/-- The embeddings with image in an open subset model those sending the centres into it. -/
theorem isWeakEquivalence_singPart_rangeUp {C : Set D}
    (hC : ∀ W : Set D, IsOpen W → C ⊆ W →
      ∃ φ : C(unitInterval, D ⟶ D), φ 0 = 𝟙 D ∧
        (∀ t, ∀ x ∈ C, Hom.toContinuousMap (φ t) x = x) ∧
          range (Hom.toContinuousMap (φ 1)) ⊆ W)
    {V : Set M} (hV : IsOpen V) :
    Canon.IsWeakEquivalence (Subfunctor.homOfLe
      (TopCat.singPart_mono (rangeUp_subset_homsMapping C V))) := by
  refine TopCat.isWeakEquivalence_singPart_of_deformations
    (rangeUp_subset_homsMapping C V) fun K hK hKV => ?_
  obtain ⟨φ, h₀, hfix, h₁⟩ := exists_deformation_of_shrinking hC hV
    (hK.image continuous_uliftDown) (by rintro _ ⟨e, he, rfl⟩; exact hKV he)
  refine ⟨⟨fun p => ⟨φ p.1 ≫ p.2.down⟩, continuous_uliftUp.comp ((continuous_path_comp φ).comp
    (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))⟩, ?_, ?_, ?_, ?_⟩
  · intro e
    exact congrArg ULift.up ((congrArg (· ≫ e.down) h₀).trans (Category.id_comp _))
  · exact fun a e he => (range_toContinuousMap_comp_subset _ _).trans he
  · intro a e he x hx
    show Hom.toContinuousMap (φ a ≫ e.down) x ∈ V
    rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, hfix a x hx]
    exact he hx
  · exact fun e he => h₁ _ ⟨e, he, rfl⟩

/-! ### Covers -/

variable (B : Set (Opens M))

/-- The member at a vertex of the nerve of a family of open subsets. -/
abbrev memberAt (t : (nerve (ULift.{u + 1} B)) _⦋0⦌) : Set M :=
  ((t.obj 0).down.1 : Set M)

theorem memberAt_mono (e : (nerve (ULift.{u + 1} B)) _⦋1⦌) :
    memberAt B ((nerve (ULift.{u + 1} B)).δ 1 e) ⊆
      memberAt B ((nerve (ULift.{u + 1} B)).δ 0 e) := by
  exact (leOfHom (e.map' 0 1) : e.obj 0 ≤ e.obj 1)

/-- The singular simplices of embeddings into the members grow along the edges. -/
theorem singPart_rangeUp_mono (D : Surface.{u} s) (e : (nerve (ULift.{u + 1} B)) _⦋1⦌) :
    TopCat.singPart (homTop D M)
        (rangeUp D (memberAt B ((nerve (ULift.{u + 1} B)).δ 1 e))) ≤
      TopCat.singPart (homTop D M)
        (rangeUp D (memberAt B ((nerve (ULift.{u + 1} B)).δ 0 e))) :=
  TopCat.singPart_mono (rangeUp_mono (memberAt_mono B e))

/-- The singular simplices of embeddings sending points into the members grow along the edges. -/
theorem singPart_homsMapping_mono (D : Surface.{u} s) (C : Set D)
    (e : (nerve (ULift.{u + 1} B)) _⦋1⦌) :
    TopCat.singPart (homTop D M)
        (homsMapping D C (memberAt B ((nerve (ULift.{u + 1} B)).δ 1 e))) ≤
      TopCat.singPart (homTop D M)
        (homsMapping D C (memberAt B ((nerve (ULift.{u + 1} B)).δ 0 e))) :=
  TopCat.singPart_mono (homsMapping_mono (memberAt_mono B e))

variable {B}
variable (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B)

include hinf in
/-- The members containing a set form a weakly contractible part of the index. -/
theorem isWeakEquivalence_terminal_membersContaining {P : Set M}
    (hP : ∃ V ∈ B, P ⊆ (V : Set M)) :
    Canon.IsWeakEquivalence (terminal.from
      ((nerve (ULift.{u + 1} B)).fullSubcomplex_o fun t => P ⊆ memberAt B t : SSet.{u + 1})) := by
  obtain ⟨V₀, hV₀, hPV₀⟩ := hP
  let Q : Set (ULift.{u + 1} B) := {V | P ⊆ (V.down.1 : Set M)}
  let G : Q → Q := fun V =>
    ⟨⟨⟨V.1.down.1 ⊓ V₀, hinf _ V.1.down.2 _ hV₀⟩⟩, subset_inter V.2 hPV₀⟩
  have h : Canon.IsWeakEquivalence (terminal.from (nerve Q)) :=
    SSet.isWeakEquivalence_terminalFrom_nerve_of_choice G ⟨⟨⟨V₀, hV₀⟩⟩, hPV₀⟩
      (fun V => ⟨CategoryTheory.homOfLE (show V.1.down.1 ⊓ V₀ ≤ V.1.down.1 from inf_le_left)⟩)
      (fun V => ⟨CategoryTheory.homOfLE (show V.1.down.1 ⊓ V₀ ≤ V₀ from inf_le_right)⟩)
      fun {V W} f => ⟨CategoryTheory.homOfLE (show V.1.down.1 ⊓ V₀ ≤ W.1.down.1 ⊓ V₀ from
        inf_le_inf_right V₀ ((leOfHom f : V ≤ W) : V.1.down.1 ≤ W.1.down.1))⟩
  let e : nerve Q ≅
      ((nerve (ULift.{u + 1} B)).fullSubcomplex_o fun t => P ⊆ memberAt B t : SSet.{u + 1}) :=
    { hom :=
        { app := fun m => ↾fun x =>
            ⟨(nerveMap (Subtype.mono_coe (· ∈ Q)).functor).app m x, fun i => (x.obj i).2⟩
          naturality := fun _ _ _ => rfl }
      inv :=
        { app := fun _ => ↾fun x =>
            Monotone.functor (f := fun i => (⟨x.1.obj i, x.2 i⟩ : Q))
              fun _ _ hij => leOfHom (x.1.map (CategoryTheory.homOfLE hij))
          naturality := fun _ _ _ => rfl } }
  have : IsIso e.inv := e.isIso_inv
  have := (Canon.IsWeakEquivalence.of_isIso e.inv).comp h
  rwa [terminal.comp_from] at this

variable (hfin : ∀ P : Set M, P.Finite →
  (∀ x ∈ P, ∃ f : plane.{u} s ⟶ M, x ∈ range (Hom.toContinuousMap f)) →
    ∃ V ∈ B, P ⊆ (V : Set M))

omit hinf hfin in
/-- The images of the points of a disjoint union of planes lie in embedded planes. -/
theorem exists_plane_apply_mem_range (hD : D.IsDiskUnion false) (e : D ⟶ M) (z : D) :
    ∃ f : plane.{u} s ⟶ M, Hom.toContinuousMap e z ∈ range (Hom.toContinuousMap f) := by
  obtain ⟨f, p, hp⟩ := mem_planePoints_iff.1
    ((planePoints_eq_top hD).symm ▸ Opens.mem_top z : z ∈ D.planePoints)
  exact ⟨f ≫ e, p, by rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, hp]⟩

include hinf hfin in
/-- **Embeddings in a cover.** The embeddings of a disjoint union of planes with image in a
member model all of them. -/
theorem isWeakEquivalence_snd_rangeUp (hD : D.IsDiskUnion false) :
    Canon.IsWeakEquivalence ((SSet.mappingSimplex fun t =>
      TopCat.singPart (homTop D M) (rangeUp D (memberAt B t))).ι ≫
        snd (nerve (ULift.{u + 1} B)) (TopCat.toSSet.obj (homTop D M))) := by
  obtain ⟨C, hCf, hC⟩ := hD.exists_shrinking
  refine (SSet.mappingSimplex.isWeakEquivalence_snd_iff_of_map
    (F := fun t => TopCat.singPart (homTop D M) (homsMapping D C (memberAt B t))) (g := 𝟙 _)
    (fun t => TopCat.singPart_mono (rangeUp_subset_homsMapping C _))
    (singPart_rangeUp_mono B D) (singPart_homsMapping_mono B D C) (.of_isIso _) fun t =>
      isWeakEquivalence_singPart_rangeUp hC (t.obj 0).down.1.2).2 ?_
  refine TopCat.isWeakEquivalence_snd_singPart_cover _
    (fun t => isOpen_homsMapping hCf (t.obj 0).down.1.2) (fun e => ?_) fun K _ hK => ?_
  · obtain ⟨V, hV, h⟩ := hfin _ (hCf.image (Hom.toContinuousMap e.down)) fun y hy => by
      obtain ⟨z, -, rfl⟩ := hy
      exact exists_plane_apply_mem_range hD e.down z
    exact ⟨nerveEquiv.symm (ULift.up ⟨V, hV⟩), fun z hz => h ⟨z, hz, rfl⟩⟩
  · let P : Set M := ⋃ e ∈ K, Hom.toContinuousMap e.down '' C
    have hiff : ∀ V : Set M, P ⊆ V ↔ K ⊆ homsMapping D C V := fun V =>
      ⟨fun h e he x hx => h (mem_biUnion he ⟨x, hx, rfl⟩),
        fun h => iUnion₂_subset fun e he => image_subset_iff.2 (h he)⟩
    obtain ⟨t, ht⟩ := hK
    have h := isWeakEquivalence_terminal_membersContaining hinf (P := P)
      ⟨_, (t.obj 0).down.2, (hiff _).2 ht⟩
    rw [funext fun t : (nerve (ULift.{u + 1} B)) _⦋0⦌ => propext (hiff (memberAt B t))] at h
    exact h

include hinf hfin in
/-- **Pairs of embeddings in a cover.** Pairs of embeddings of disjoint unions of planes with
images in one member model all pairs. -/
theorem isWeakEquivalence_snd_rangeUp_pair {D' : Surface.{u} s} (hD : D.IsDiskUnion false)
    (hD' : D'.IsDiskUnion false) :
    Canon.IsWeakEquivalence ((SSet.mappingSimplex (SSet.pairFamily
      (fun t => TopCat.singPart (homTop D M) (rangeUp D (memberAt B t)))
      fun t => TopCat.singPart (homTop D' M) (rangeUp D' (memberAt B t)))).ι ≫
        snd (nerve (ULift.{u + 1} B))
          (TopCat.toSSet.obj (homTop D M) ⊗ TopCat.toSSet.obj (homTop D' M))) := by
  obtain ⟨C, hCf, hC⟩ := hD.exists_shrinking
  obtain ⟨C', hC'f, hC'⟩ := hD'.exists_shrinking
  refine (SSet.isWeakEquivalence_snd_pairFamily_iff
    (A := fun t => TopCat.singPart (homTop D M) (homsMapping D C (memberAt B t)))
    (B := fun t => TopCat.singPart (homTop D' M) (homsMapping D' C' (memberAt B t)))
    (g₁ := 𝟙 _) (g₂ := 𝟙 _)
    (singPart_rangeUp_mono B D) (singPart_rangeUp_mono B D')
    (singPart_homsMapping_mono B D C) (singPart_homsMapping_mono B D' C')
    (fun t => TopCat.singPart_mono (rangeUp_subset_homsMapping C _))
    (fun t => TopCat.singPart_mono (rangeUp_subset_homsMapping C' _))
    (.of_isIso _) (.of_isIso _)
    (fun t => isWeakEquivalence_singPart_rangeUp hC (t.obj 0).down.1.2)
    fun t => isWeakEquivalence_singPart_rangeUp hC' (t.obj 0).down.1.2).2 ?_
  refine (SSet.mappingSimplex.isWeakEquivalence_snd_preimage_iff _
    (TopCat.toSSetProdIso _ _)).1 ?_
  rw [funext (TopCat.singPart_prod (homTop D M) (homTop D' M)
    (fun t => homsMapping D C (memberAt B t)) fun t => homsMapping D' C' (memberAt B t))]
  refine TopCat.isWeakEquivalence_snd_singPart_cover _
    (fun t => (isOpen_homsMapping hCf (t.obj 0).down.1.2).prod
      (isOpen_homsMapping hC'f (t.obj 0).down.1.2)) (fun x => ?_) fun K _ hK => ?_
  · obtain ⟨V, hV, h⟩ := hfin (Hom.toContinuousMap x.1.down '' C ∪
        Hom.toContinuousMap x.2.down '' C') ((hCf.image _).union (hC'f.image _)) fun y hy => by
      rcases hy with ⟨z, -, rfl⟩ | ⟨z, -, rfl⟩
      exacts [exists_plane_apply_mem_range hD x.1.down z,
        exists_plane_apply_mem_range hD' x.2.down z]
    exact ⟨nerveEquiv.symm (ULift.up ⟨V, hV⟩),
      fun z hz => h (Or.inl ⟨z, hz, rfl⟩), fun z hz => h (Or.inr ⟨z, hz, rfl⟩)⟩
  · let P : Set M := ⋃ e ∈ K,
      Hom.toContinuousMap e.1.down '' C ∪ Hom.toContinuousMap e.2.down '' C'
    have hiff : ∀ V : Set M, P ⊆ V ↔ K ⊆ homsMapping D C V ×ˢ homsMapping D' C' V := fun V =>
      ⟨fun h e he => ⟨fun x hx => h (mem_biUnion he (Or.inl ⟨x, hx, rfl⟩)),
        fun x hx => h (mem_biUnion he (Or.inr ⟨x, hx, rfl⟩))⟩,
        fun h => iUnion₂_subset fun e he =>
          union_subset (image_subset_iff.2 (h he).1) (image_subset_iff.2 (h he).2)⟩
    obtain ⟨t, ht⟩ := hK
    have h := isWeakEquivalence_terminal_membersContaining hinf (P := P)
      ⟨_, (t.obj 0).down.2, (hiff _).2 ht⟩
    rw [funext fun t : (nerve (ULift.{u + 1} B)) _⦋0⦌ => propext (hiff (memberAt B t))] at h
    exact h

end FactorizationHomology.Surface

end
