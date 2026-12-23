/-
Open disks in disjoint unions of surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.FamilyDiscs
import Canon.Lemmas.FactorizationHomology.PlanePoints
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.DisjointCover
import Canon.Lemmas.InfinityCat.OperadicNervePush

/-!
# Open disks in disjoint unions of surfaces

The preimage of an open disk along an embedding with open and closed image is an open disk, as
planes are connected, and in a disjoint union the open disks are the families of open disks of
the summands.  So for the push of a family along a map of pointed finite sets the open disks of
the target, with open disks of the discarded members, index families of disks over both ends,
cofinal in both, and the pushes of these families form a natural transformation.

## Main definitions and results

* `FactorizationHomology.Mfld2Op.discPreimage`
* `FactorizationHomology.Mfld2Op.PushDiscs`, `FactorizationHomology.Mfld2Op.sourceDiscs`,
  `FactorizationHomology.Mfld2Op.targetDiscs`
* `FactorizationHomology.Mfld2Op.isCofinal_sourceDiscs`,
  `FactorizationHomology.Mfld2Op.isCofinal_targetDiscs`
* `FactorizationHomology.Mfld2Op.exists_pushDiscsTransformation`
-/

universe u

open CategoryTheory Simplicial Opposite Limits Set TopologicalSpace MonoidalCategory
open InfinityCat InfinityCat.OperadicNerve
open CategoryTheory (nerveMap)
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace SSet

variable {T : Type u} [Preorder T]

/-- Monotone maps to finitely many ordered sets which together are bijective and reflect the
order identify the nerve with the product of the nerves. -/
theorem isIso_pi_lift_nerveMap {n : ℕ} {P : Fin n → Type u} [∀ i, Preorder (P i)]
    (e : ∀ i, T →o P i) (hle : ∀ a b, (∀ i, e i a ≤ e i b) → a ≤ b)
    (hinj : ∀ a b, (∀ i, e i a = e i b) → a = b)
    (hsurj : ∀ p : ∀ i, P i, ∃ t, ∀ i, e i t = p i) :
    IsIso (Pi.lift fun i => nerveMap (e i).monotone.functor) := by
  refine InfinityCat.isIso_pi_lift_of_bijective _ _ (fun m c c' h => ?_) fun m z => ?_
  · exact preorderChain_ext fun j => hinj _ _ fun i =>
      congrArg (fun d : ComposableArrows (P i) m.unop.len => d.obj j) (h i)
  · choose t ht using fun j => hsurj fun i => (z i).obj j
    refine ⟨Monotone.functor (f := t) fun j j' hjj' => hle _ _ fun i => ?_,
      fun i => preorderChain_ext fun j => ht j i⟩
    rw [ht, ht]
    exact leOfHom ((z i).map (homOfLE hjj'))

/-- The projection of the nerve of a product with an ordered set with a least element, given by
two monotone maps, is cofinal. -/
theorem isCofinal_nerveMap_of_orderBot_factor {A R : Type u} [Preorder A] [Preorder R] [OrderBot R]
    (p : T →o A) (r : T →o R) (hle : ∀ a b, p a ≤ p b → r a ≤ r b → a ≤ b)
    (hinj : ∀ a b, p a = p b → r a = r b → a = b)
    (hsurj : ∀ a b, ∃ t, p t = a ∧ r t = b) : IsCofinal (nerveMap p.monotone.functor) := by
  let f : nerve T ⟶ nerve A ⊗ nerve R :=
    lift (nerveMap p.monotone.functor) (nerveMap r.monotone.functor)
  have : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun m => (isIso_iff_bijective _).2 ⟨fun c c' h => ?_, fun z => ?_⟩
    · exact preorderChain_ext fun j => hinj _ _
        (congrArg (fun w : (nerve A ⊗ nerve R).obj m => w.1.obj j) h)
        (congrArg (fun w : (nerve A ⊗ nerve R).obj m => w.2.obj j) h)
    · choose t htp htr using fun j => hsurj (z.1.obj j) (z.2.obj j)
      refine ⟨Monotone.functor (f := t) fun j j' hjj' => hle _ _ ?_ ?_,
        Prod.ext (preorderChain_ext fun j => htp j) (preorderChain_ext fun j => htr j)⟩
      · rw [htp, htp]
        exact leOfHom (z.1.map (homOfLE hjj'))
      · rw [htr, htr]
        exact leOfHom (z.2.map (homOfLE hjj'))
  have h := (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso f)).comp
    (isCofinal_fst_nerve_of_orderBot (R := R) (nerve A))
  rwa [CartesianMonoidalCategory.lift_fst] at h

end SSet

namespace FactorizationHomology.Surface

variable {s : Bool}

/-- An embedding of the plane into the target of an embedding with open and closed image which
meets this image factors through it. -/
theorem exists_plane_comp_eq_of_isClopen {A B : Surface.{u} s} {f : A ⟶ B}
    (hf : IsClopen (range (Hom.toContinuousMap f))) (φ : plane.{u} s ⟶ B)
    (h : ∃ y, Hom.toContinuousMap φ y ∈ range (Hom.toContinuousMap f)) :
    ∃ ψ : plane.{u} s ⟶ A, ψ ≫ f = φ := by
  obtain ⟨y, hy⟩ := h
  refine exists_comp_eq_of_range_subset f φ ?_
  exact (isPreconnected_range (Hom.toContinuousMap φ).continuous).subset_left_of_subset_union
    hf.2 hf.1.isOpen_compl disjoint_compl_right (by rw [union_compl_self]; exact subset_univ _)
    ⟨_, ⟨y, rfl⟩, hy⟩

/-- The preimage of an open disk under an embedding with open and closed image is an open
disk. -/
theorem IsDiscOpen.comap {A B : Surface.{u} s} (f : A ⟶ B)
    (hf : IsClopen (range (Hom.toContinuousMap f))) {V : Opens B} (hV : B.IsDiscOpen V) :
    A.IsDiscOpen (Opens.comap (Hom.toContinuousMap f) V) := by
  obtain ⟨D, g, hD, hg⟩ := hV
  obtain ⟨k, φ, hφ⟩ := hD.exists_isDisjointUnion
  let ι := {a : Fin k //
    ∃ y, Hom.toContinuousMap (φ a ≫ g) y ∈ range (Hom.toContinuousMap f)}
  choose ψ hψ using fun a : ι => exists_plane_comp_eq_of_isClopen hf (φ a.1 ≫ g) a.2
  have hψ' : ∀ (a : ι) (y : plane.{u} s), Hom.toContinuousMap f (Hom.toContinuousMap (ψ a) y) =
      Hom.toContinuousMap g (Hom.toContinuousMap (φ a.1) y) := fun a y => by
    have h := congrArg (fun l => Hom.toContinuousMap l y) (hψ a)
    simp only [Hom.toContinuousMap_comp] at h
    exact h
  obtain ⟨D', g', hD', hg'⟩ := exists_isDiskUnion_range_eq false ψ fun a b hab =>
    disjoint_left.2 fun x ⟨y, hy⟩ ⟨z, hz⟩ =>
      disjoint_left.1 (hφ.2.1 fun e => hab (Subtype.ext e)) ⟨y, rfl⟩ ⟨z, Hom.injective g (by
        show Hom.toContinuousMap g (Hom.toContinuousMap (φ b.1) z) =
          Hom.toContinuousMap g (Hom.toContinuousMap (φ a.1) y)
        rw [← hψ', ← hψ', hy, hz])⟩
  refine ⟨D', g', hD', hg'.trans (Set.ext fun x => ?_)⟩
  simp only [mem_iUnion, mem_range, Opens.coe_comap, mem_preimage]
  constructor
  · rintro ⟨a, y, rfl⟩
    rw [hψ', ← hg]
    exact mem_range_self _
  · intro hx
    rw [← hg] at hx
    obtain ⟨d, hd⟩ := hx
    obtain ⟨a, y, rfl⟩ := mem_iUnion.1 (hφ.2.2.1.ge (mem_univ d))
    have ha : ∃ z, Hom.toContinuousMap (φ a ≫ g) z ∈ range (Hom.toContinuousMap f) :=
      ⟨y, x, by rw [Hom.toContinuousMap_comp]; exact hd.symm⟩
    exact ⟨⟨a, ha⟩, y, Hom.injective f ((hψ' _ y).trans hd)⟩

/-- The empty open subset is an open disk. -/
theorem isDiscOpen_bot (M : Surface.{u} s) : M.IsDiscOpen ⊥ := by
  obtain ⟨D, g, hD, hg⟩ := exists_isDiskUnion_range_eq false
    (fun i : Empty => (i.elim : plane.{u} s ⟶ M)) fun i => i.elim
  exact ⟨D, g, hD, hg.trans (by simp)⟩

/-- Embeddings whose images form a disjoint union of the preimages of the image of an embedding
exhibit its source as their disjoint union. -/
theorem isDisjointUnion_of_preimage {ι : Type} [Finite ι] {M C : ι → Surface.{u} s}
    {S D : Surface.{u} s} {inc : ∀ i, M i ⟶ S} (hS : IsDisjointUnion (forget.{u} s) M S inc)
    (d : D ⟶ S) (c : ∀ i, C i ⟶ M i)
    (hc : ∀ i, range (Hom.toContinuousMap (c i)) =
      Hom.toContinuousMap (inc i) ⁻¹' range (Hom.toContinuousMap d))
    (k : ∀ i, C i ⟶ D) (hk : ∀ i, k i ≫ d = c i ≫ inc i) :
    IsDisjointUnion (forget.{u} s) C D k := by
  have hk' : ∀ i x, Hom.toContinuousMap d (Hom.toContinuousMap (k i) x) =
      Hom.toContinuousMap (inc i) (Hom.toContinuousMap (c i) x) := fun i x => by
    have h := congrArg (fun l => Hom.toContinuousMap l x) (hk i)
    simp only [Hom.toContinuousMap_comp] at h
    exact h
  refine isDisjointUnion_of_cover k (fun i j hij => ?_) (eq_univ_of_forall fun x => ?_)
  · refine disjoint_left.2 fun z ⟨a, ha⟩ ⟨b, hb⟩ =>
      disjoint_left.1 (hS.2.1 hij) ⟨Hom.toContinuousMap (c i) a, rfl⟩
        ⟨Hom.toContinuousMap (c j) b, ?_⟩
    show Hom.toContinuousMap (inc j) (Hom.toContinuousMap (c j) b) =
      Hom.toContinuousMap (inc i) (Hom.toContinuousMap (c i) a)
    rw [← hk', ← hk', ha, hb]
  · obtain ⟨i, p, hp⟩ := mem_iUnion.1 (hS.2.2.1.ge (mem_univ (Hom.toContinuousMap d x)))
    obtain ⟨z, rfl⟩ := (hc i).ge (show p ∈ _ from ⟨x, hp.symm⟩)
    exact mem_iUnion.2 ⟨i, z, Hom.injective d ((hk' i z).trans hp)⟩

end FactorizationHomology.Surface

namespace FactorizationHomology.Mfld2Op

variable {s : Bool}

instance (M : Surface.{u} s) : OrderBot (DiscOpens M) where
  bot := ⟨⟨⊥, M.isDiscOpen_bot⟩⟩
  bot_le V := (bot_le : (⊥ : Opens M) ≤ V.down.1)

/-- The preimage of open disks along an embedding with open and closed image. -/
def discPreimage {A B : Surface.{u} s} (f : A ⟶ B)
    (hf : IsClopen (range (Surface.Hom.toContinuousMap f))) : DiscOpens B →o DiscOpens A where
  toFun V := ⟨⟨Opens.comap (Surface.Hom.toContinuousMap f) V.down.1, V.down.2.comap f hf⟩⟩
  monotone' _ _ h := Opens.comap_mono _ h

theorem range_discHom_discPreimage {A B : Surface.{u} s} (f : A ⟶ B)
    (hf : IsClopen (range (Surface.Hom.toContinuousMap f))) (V : DiscOpens B) :
    range (Surface.Hom.toContinuousMap (discHom (discPreimage f hf V))) =
      Surface.Hom.toContinuousMap f ⁻¹' range (Surface.Hom.toContinuousMap (discHom V)) := by
  rw [range_discHom, range_discHom]
  rfl

section Push

variable (X : Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)) {l : ℕ}
  (α : Fin X.1 → Option (Fin l)) (Y : Fin l → Surface.{u} s)
  (inc : ∀ (j : Fin l) (i : {i : Fin X.1 // α i = some j}), X.2 i ⟶ Y j)
  (hY : ∀ j, IsDisjointUnion (Surface.forget.{u} s)
    (fun i : {i : Fin X.1 // α i = some j} => X.2 i) (Y j) (inc j))

/-- Open disks of the target of a push and of the discarded members. -/
@[ext]
structure PushDiscs : Type (u + 1) where
  /-- The open disks of the members of the target. -/
  target : ∀ j, DiscOpens (Y j)
  /-- The open disks of the discarded members. -/
  discarded : ∀ i : {i : Fin X.1 // α i = none}, DiscOpens (X.2 i)

instance : Preorder (PushDiscs X α Y) :=
  Preorder.lift fun t => (t.target, t.discarded)

include hY in
/-- The image of a summand is open and closed. -/
theorem isClopen_range_inc (j : Fin l) (i : {i : Fin X.1 // α i = some j}) :
    IsClopen (range (Surface.Hom.toContinuousMap (inc j i))) := by
  refine ⟨⟨?_⟩, (Surface.Hom.isOpenEmbedding _).isOpen_range⟩
  have h : (range (Surface.Hom.toContinuousMap (inc j i)))ᶜ =
      ⋃ p : {p // p ≠ i}, range (Surface.Hom.toContinuousMap (inc j p.1)) := by
    refine Set.ext fun z => ⟨fun hz => ?_, fun hz h => ?_⟩
    · obtain ⟨p, hp⟩ := mem_iUnion.1 ((hY j).2.2.1.ge (mem_univ z))
      exact mem_iUnion.2 ⟨⟨p, fun e => hz (e ▸ hp)⟩, hp⟩
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hz
      exact disjoint_left.1 ((hY j).2.1 p.2) hp h
  exact h ▸ isOpen_iUnion fun p => (Surface.Hom.isOpenEmbedding _).isOpen_range

/-- The open disks of a member of the source given by those of the target. -/
def sourceDiscs (i : Fin X.1) : PushDiscs X α Y →o DiscOpens (X.2 i) :=
  match h : α i with
  | none => ⟨fun t => t.discarded ⟨i, h⟩, fun _ _ ht => ht.2 ⟨i, h⟩⟩
  | some j => (discPreimage (inc j ⟨i, h⟩) (isClopen_range_inc X α Y inc hY j ⟨i, h⟩)).comp
      ⟨fun t => t.target j, fun _ _ ht => ht.1 j⟩

theorem sourceDiscs_of_eq_none {i : Fin X.1} (h : α i = none) (t : PushDiscs X α Y) :
    sourceDiscs X α Y inc hY i t = t.discarded ⟨i, h⟩ := by
  unfold sourceDiscs
  split
  · rfl
  · next j hj => exact absurd (h.symm.trans hj) (by simp)

theorem sourceDiscs_of_eq_some {i : Fin X.1} {j : Fin l} (h : α i = some j)
    (t : PushDiscs X α Y) :
    sourceDiscs X α Y inc hY i t =
      discPreimage (inc j ⟨i, h⟩) (isClopen_range_inc X α Y inc hY j ⟨i, h⟩) (t.target j) := by
  unfold sourceDiscs
  split
  · next hn => exact absurd (hn.symm.trans h) (by simp)
  · next j' hj' =>
    obtain rfl : j' = j := Option.some_injective _ (hj'.symm.trans h)
    rfl

/-- The open disks of a member of the target. -/
def targetDiscs (j : Fin l) : PushDiscs X α Y →o DiscOpens (Y j) :=
  ⟨fun t => t.target j, fun _ _ ht => ht.1 j⟩

include hY in
/-- The open disks of the target with those of the discarded members are the families of open
disks of the source. -/
theorem isCofinal_sourceDiscs : SSet.IsCofinal
    (Pi.lift fun i => nerveMap (sourceDiscs X α Y inc hY i).monotone.functor) := by
  have hle : ∀ a b, (∀ i, sourceDiscs X α Y inc hY i a ≤ sourceDiscs X α Y inc hY i b) →
      a ≤ b := by
    refine fun a b h => ⟨fun j z hz => ?_, fun i => ?_⟩
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 ((hY j).2.2.1.ge (mem_univ z))
      have hi := h i.1
      rw [sourceDiscs_of_eq_some X α Y inc hY i.2, sourceDiscs_of_eq_some X α Y inc hY i.2] at hi
      exact hi hz
    · have hi := h i.1
      rwa [sourceDiscs_of_eq_none X α Y inc hY i.2, sourceDiscs_of_eq_none X α Y inc hY i.2] at hi
  have hanti : ∀ {M : Surface.{u} s} {V W : DiscOpens M}, V ≤ W → W ≤ V → V = W :=
    fun h h' => ULift.ext _ _ (Subtype.ext (le_antisymm h h'))
  have := SSet.isIso_pi_lift_nerveMap (sourceDiscs X α Y inc hY) hle
    (fun a b h => by
      have h₁ := hle a b fun i => (h i).le
      have h₂ := hle b a fun i => (h i).ge
      exact PushDiscs.ext (funext fun j => hanti (h₁.1 j) (h₂.1 j))
        (funext fun i => hanti (h₁.2 i) (h₂.2 i))) fun p => ?_
  · exact SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso _)
  -- every family of open disks of the source comes from open disks of the target
  choose k φ hφ using fun i : Fin X.1 =>
    (isDiskUnion_discSurface (p i)).exists_isDisjointUnion
  have hu : ∀ j, ∃ V : DiscOpens (Y j), ∀ i : {i : Fin X.1 // α i = some j},
      Surface.Hom.toContinuousMap (inc j i) ⁻¹' (V.down.1 : Set (Y j)) = (p i.1).down.1 := by
    intro j
    let f : (Σ i : {i : Fin X.1 // α i = some j}, Fin (k i.1)) → (Surface.plane.{u} s ⟶ Y j) :=
      fun c => (φ c.1.1 c.2 ≫ discHom (p c.1.1)) ≫ inc j c.1
    obtain ⟨D, g, hD, hg⟩ := Surface.exists_isDiskUnion_range_eq false f
      fun c c' hcc' => disjoint_left.2 fun z ⟨a, ha⟩ ⟨b, hb⟩ => by
        simp only [f, Surface.Hom.toContinuousMap_comp, ContinuousMap.comp_apply] at ha hb
        obtain ⟨i, m⟩ := c
        obtain ⟨i', m'⟩ := c'
        obtain rfl : i = i' := by
          by_contra hne
          exact disjoint_left.1 ((hY j).2.1 hne) ⟨_, ha⟩ ⟨_, hb⟩
        have hmm : m ≠ m' := fun e => hcc' (congrArg (Sigma.mk i) e)
        exact disjoint_left.1 ((hφ i.1).2.1 hmm) ⟨a, rfl⟩ ⟨b, Surface.Hom.injective _
          (Surface.Hom.injective _ (hb.trans ha.symm))⟩
    refine ⟨⟨⟨⟨_, (Surface.Hom.isOpenEmbedding g).isOpen_range⟩, D, g, hD, rfl⟩⟩,
      fun i => Set.ext fun x => ?_⟩
    show Surface.Hom.toContinuousMap (inc j i) x ∈ range (Surface.Hom.toContinuousMap g) ↔ _
    rw [hg, ← range_discHom (p i.1)]
    simp only [mem_iUnion, mem_range, f, Surface.Hom.toContinuousMap_comp,
      ContinuousMap.comp_apply]
    constructor
    · rintro ⟨⟨i', m⟩, a, ha⟩
      obtain rfl : i' = i := by
        by_contra hne
        exact disjoint_left.1 ((hY j).2.1 hne) ⟨_, ha⟩ ⟨x, rfl⟩
      exact ⟨_, Surface.Hom.injective _ ha⟩
    · rintro ⟨d, rfl⟩
      obtain ⟨m, a, rfl⟩ := mem_iUnion.1 ((hφ i.1).2.2.1.ge (mem_univ d))
      exact ⟨⟨i, m⟩, a, rfl⟩
  choose V hV using hu
  refine ⟨⟨V, fun i => p i.1⟩, fun i => ?_⟩
  rcases h : α i with _ | j
  · exact sourceDiscs_of_eq_none X α Y inc hY h _
  · rw [sourceDiscs_of_eq_some X α Y inc hY h]
    exact ULift.ext _ _ (Subtype.ext (Opens.ext (hV j ⟨i, h⟩)))

/-- The open disks of the target with those of the discarded members are cofinal in those of
the target. -/
theorem isCofinal_targetDiscs : SSet.IsCofinal
    (Pi.lift fun j => nerveMap (targetDiscs X α Y j).monotone.functor) := by
  let e : ∀ j, (∀ j, DiscOpens (Y j)) →o DiscOpens (Y j) :=
    fun j => ⟨fun A => A j, fun _ _ h => h j⟩
  have := SSet.isIso_pi_lift_nerveMap e (fun a b h => h) (fun a b h => funext h)
    fun p => ⟨p, fun _ => rfl⟩
  let p : PushDiscs X α Y →o ∀ j, DiscOpens (Y j) := ⟨fun t => t.target, fun _ _ h => h.1⟩
  let r : PushDiscs X α Y →o ∀ i : {i : Fin X.1 // α i = none}, DiscOpens (X.2 i) :=
    ⟨fun t => t.discarded, fun _ _ h => h.2⟩
  have hiso : ∀ {A B : SSet.{u + 1}} (g : A ⟶ B) (_ : IsIso g), SSet.IsCofinal g := fun g _ =>
    SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso g)
  have h := (SSet.isCofinal_nerveMap_of_orderBot_factor p r (fun _ _ h h' => ⟨h, h'⟩)
    (fun _ _ h h' => PushDiscs.ext h h') fun a b => ⟨⟨a, b⟩, rfl, rfl⟩).comp
      (hiso _ this)
  refine (congrArg SSet.IsCofinal (Pi.hom_ext _ _ fun j => ?_)).mp h
  rw [Category.assoc, Pi.lift_π, Pi.lift_π]
  exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun c =>
    SSet.preorderChain_ext fun _ => rfl

/-- The open disks of the target continued by it, as families of open disks. -/
abbrev targetDiagram :
    WithTop (PushDiscs X α Y) ⥤ Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) :=
  discsFamilyFunctor (Fam.ofFn (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) Y)
    (targetDiscs X α Y)

/-- The open disks of the source continued by it, as families of open disks. -/
abbrev sourceDiagram :
    WithTop (PushDiscs X α Y) ⥤ Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) :=
  discsFamilyFunctor X (sourceDiscs X α Y inc hY)

include hY in
/-- The image of an open disk of a summand is the preimage of that of the disjoint union. -/
theorem range_discArrow_sourceDiscs {j : Fin l} (i : {i : Fin X.1 // α i = some j})
    (a : WithTop (PushDiscs X α Y)) :
    range (Surface.Hom.toContinuousMap
        (discArrow (X.2 i.1) (WithTop.map (sourceDiscs X α Y inc hY i.1) a))) =
      Surface.Hom.toContinuousMap (inc j i) ⁻¹' range (Surface.Hom.toContinuousMap
        (discArrow (Y j) (WithTop.map (targetDiscs X α Y j) a))) := by
  induction a using WithTop.recTopCoe with
  | top =>
    show range (Surface.Hom.toContinuousMap (𝟙 (X.2 i.1))) =
      Surface.Hom.toContinuousMap (inc j i) ⁻¹' range (Surface.Hom.toContinuousMap (𝟙 (Y j)))
    rw [Surface.Hom.toContinuousMap_id, Surface.Hom.toContinuousMap_id]
    simp
  | coe t =>
    show range (Surface.Hom.toContinuousMap (discHom (sourceDiscs X α Y inc hY i.1 t))) = _
    rw [sourceDiscs_of_eq_some X α Y inc hY i.2]
    exact range_discHom_discPreimage _ _ _

include hY in
/-- The pushes of the families of open disks of the source form a natural transformation to
those of the target, which ends at the push of the family. -/
theorem exists_pushDiscsTransformation :
    ∃ η : sourceDiagram X α Y inc hY ⟶ targetDiagram X α Y,
      η.app ⊤ = Fam.pushHom X α Y inc hY ∧
      ∀ a, IsCoCartesianEdge (proj (Surface.forget.{u} s) (Surface.continuous_comp.{u} s))
        (edge (η.app a)) := by
  let cs := fun (a : WithTop (PushDiscs X α Y)) (i : Fin X.1) =>
    discArrow (X.2 i) (WithTop.map (sourceDiscs X α Y inc hY i) a)
  let ct := fun (a : WithTop (PushDiscs X α Y)) (j : Fin l) =>
    discArrow (Y j) (WithTop.map (targetDiscs X α Y j) a)
  choose k hk using fun (a : WithTop (PushDiscs X α Y)) (j : Fin l)
      (i : {i : Fin X.1 // α i = some j}) =>
    Surface.exists_comp_eq_of_range_subset (ct a j) (cs a i.1 ≫ inc j i) (by
      rintro _ ⟨x, rfl⟩
      have h := (range_discArrow_sourceDiscs X α Y inc hY i a).le ⟨x, rfl⟩
      rw [Surface.Hom.toContinuousMap_comp]
      exact h)
  have hd := fun a j => Surface.isDisjointUnion_of_preimage (hY j) (ct a j)
    (fun i => cs a i.1) (fun i => range_discArrow_sourceDiscs X α Y inc hY i a) (k a j) (hk a j)
  let S := (sourceDiagram X α Y inc hY).obj
  let app := fun a => Fam.pushHom ((sourceDiagram X α Y inc hY).obj a) α
    (fun j => discObj (Y j) (WithTop.map (targetDiscs X α Y j) a)) (k a) (hd a)
  refine ⟨{ app := app, naturality := fun a b f => Subtype.ext (funext fun (i : Fin X.1) => ?_) },
    Subtype.ext (funext fun (i : Fin X.1) => ?_), fun a =>
      isCoCartesianEdge_edge_pushHom ((sourceDiagram X α Y inc hY).obj a) α _ (k a) (hd a)⟩
  · show Fam.compComponent (((sourceDiagram X α Y inc hY).map f).1 i) (app b).1 =
      Fam.compComponent ((app a).1 i) ((targetDiagram X α Y).map f).1
    rcases h : α i with _ | j
    · refine (Fam.compComponent_inr_of_eq_inl _
        (Fam.pushHom_apply_of_eq_none (S b) α _ (k b) (hd b) h)).trans (Eq.symm ?_)
      exact (congrArg (fun z => Fam.compComponent z _)
        (Fam.pushHom_apply_of_eq_none (S a) α _ (k a) (hd a) h)).trans rfl
    · rw [Fam.pushHom_apply_of_eq_some (S a) α _ (k a) (hd a) h]
      refine (Fam.compComponent_inr_of_eq_inr _
        (Fam.pushHom_apply_of_eq_some (S b) α _ (k b) (hd b) h)).trans (Eq.symm ?_)
      refine (Fam.compComponent_inr_of_eq_inr _ rfl).trans ?_
      refine congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ?_))
      have := Surface.mono_of_hom (ct b j)
      have hab : WithTop.map (targetDiscs X α Y j) a ≤ WithTop.map (targetDiscs X α Y j) b :=
        (targetDiscs X α Y j).monotone.withTop_map (leOfHom f)
      have hab' : WithTop.map (sourceDiscs X α Y inc hY i) a ≤
          WithTop.map (sourceDiscs X α Y inc hY i) b :=
        (sourceDiscs X α Y inc hY i).monotone.withTop_map (leOfHom f)
      have key : k a j ⟨i, h⟩ ≫ discLE (Y j) hab = discLE (X.2 i) hab' ≫ k b j ⟨i, h⟩ := by
        rw [← cancel_mono (ct b j), Category.assoc, Category.assoc, discLE_comp, hk b j ⟨i, h⟩,
          ← Category.assoc]
        exact (hk a j ⟨i, h⟩).trans (congrArg (· ≫ inc j ⟨i, h⟩) (discLE_comp _ hab')).symm
      exact key
  · rcases h : α i with _ | j
    · exact (Fam.pushHom_apply_of_eq_none (S ⊤) α _ (k ⊤) (hd ⊤) h).trans
        (Fam.pushHom_apply_of_eq_none X α Y inc hY h).symm
    · refine (Fam.pushHom_apply_of_eq_some (S ⊤) α _ (k ⊤) (hd ⊤) h).trans (Eq.trans ?_
        (Fam.pushHom_apply_of_eq_some X α Y inc hY h).symm)
      have e : k ⊤ j ⟨i, h⟩ = inc j ⟨i, h⟩ :=
        (Category.comp_id _).symm.trans ((hk ⊤ j ⟨i, h⟩).trans (Category.id_comp _))
      exact congrArg (fun m : X.2 i ⟶ Y j =>
        (Sum.inr ⟨j, m⟩ : Fam.Component X (Fam.ofFn _ _ Y) i)) e

end Push

end FactorizationHomology.Mfld2Op
