/-
The surfaces and classes of the generators over an input of the circle.
-/
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.BordismPresentation.Signature.Forget.Paragraph
import Canon.Lemmas.BordismPresentation.Signature.Proofs.SplitForm
import Canon.Lemmas.BordismPresentation.Signature.Reached
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Loops

/-!
# The surfaces and classes of the generators

Let a model of the braided presentation in a componentwise-signature bordism bicategory be
forwarded to an input of the circle.  The surfaces of its generating 1-morphisms are then
connected and meet their ends, and the classes of its generating 2-morphisms are connected and
reached.  For an invertible class of bordisms carries connected surfaces to connected ones, each
of its components meeting both ends.

## Main results

* `BordismPresentation.Signature.connectedSpace_of_iso`, `IsConnectedClass.of_surjective`.
* `BordismPresentation.Signature.connectedSpace_generator`, `exists_inPoint_or_outPoint`.
* `BordismPresentation.Signature.connectedSpace_manifold`, `exists_isReached_generator`.
-/

open scoped Manifold ContDiff
open Set Function Topology
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.TwoBordism

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {S T U : BordismB M N}

/-- A representative of a connected class is connected. -/
theorem IsConnectedClass.connectedSpace {c : Class S T} (h : IsConnectedClass c)
    {X : TwoBordism S T} (hX : Class.mk X = c) : ConnectedSpace X.carrier := by
  obtain ⟨V, rfl, hV⟩ := h
  obtain ⟨ψ, -⟩ := Class.mk_eq_mk_iff.1 hX.symm
  exact ψ.surjective.connectedSpace ψ.continuous

/-- Every component of an invertible class of bordisms meets the source and the target. -/
theorem exists_collars_mem_component {e : Class S T} {e' : Class T S}
    (h : e.vcomp e' = Class.id S) (h' : e'.vcomp e = Class.id T) {W : TwoBordism S T}
    (hW : Class.mk W = e) (w : W.carrier) :
    (∃ s, W.sourceCollar (halfLineMk 0, s) ∈ connectedComponent w) ∧
      ∃ t, W.targetCollar (halfLineMk 0, t) ∈ connectedComponent w := by
  have h0 := (halfLine_coord_eq_zero_iff (halfLineMk 0)).2 rfl
  have ends : ∀ {S : BordismB M N} (z : (TwoBordism.cylinder S).carrier),
      (∃ s, (TwoBordism.cylinder S).sourceCollar (halfLineMk 0, s) ∈ connectedComponent z) ∧
        ∃ s, (TwoBordism.cylinder S).targetCollar (halfLineMk 0, s) ∈ connectedComponent z := by
    rintro S ⟨u, s⟩
    have hc := isPreconnected_range (f := fun v : Icc (0 : ℝ) 1 => ((v, s) :
      Icc (0 : ℝ) 1 × S.carrier)) (by fun_prop)
    refine ⟨⟨s, hc.subset_connectedComponent ⟨u, rfl⟩ ⟨_, rfl⟩⟩,
      ⟨s, hc.subset_connectedComponent ⟨u, rfl⟩ ⟨_, rfl⟩⟩⟩
  constructor
  · obtain ⟨W₁, W₂, Z, j₁, j₂, -, h₂, hZ, hg⟩ := Class.isVComp_vcomp e' e
    obtain ⟨φ, -, εφ, hεφ, hφs, -, -, -⟩ := Class.mk_eq_mk_iff.1 (h'.symm.trans hZ.symm)
    obtain ⟨ρ, -, ερ, hερ, hρs, -, -, -⟩ := Class.mk_eq_mk_iff.1 (h₂.trans hW.symm)
    obtain ⟨⟨⟨hj₁, hj₂⟩, ⟨-, hi₂⟩, ⟨hcov, heq⟩, -⟩, ⟨ε, hε, hs⟩, -⟩ := id hg
    obtain ⟨q, hq' | ⟨t, rfl⟩, hqw⟩ := exists_mem_or_seam
      (a := fun p => W₂.sourceCollar (halfLineMk 0, p)) hj₂ hj₁ hi₂
      ((union_comm _ _).trans hcov) (fun p q e => ((heq q p).1 e.symm).imp fun _ => And.symm)
      (P := (∅ : Set W₂.carrier))
      (Q := range fun p => W₁.sourceCollar (halfLineMk 0, p)) (fun z => by
        obtain ⟨s, hsz⟩ := (ends (φ.symm z)).1
        refine ⟨_, Or.inr ⟨_, ⟨s, rfl⟩, hs (halfLineMk 0, s) (h0.trans_lt hε)⟩, ?_⟩
        rw [← hφs (halfLineMk 0, s) (h0.trans_lt hεφ)]
        simpa using φ.continuous.image_connectedComponent_subset _ ⟨_, hsz, rfl⟩) (ρ.symm w)
    · exact absurd hq' (Set.notMem_empty _)
    · refine ⟨t, ?_⟩
      rw [← hρs (halfLineMk 0, t) (h0.trans_lt hερ)]
      simpa using ρ.continuous.image_connectedComponent_subset _ ⟨_, hqw, rfl⟩
  · obtain ⟨W₁, W₂, Z, j₁, j₂, h₁, -, hZ, hg⟩ := Class.isVComp_vcomp e e'
    obtain ⟨φ, -, εφ, hεφ, -, hφt, -, -⟩ := Class.mk_eq_mk_iff.1 (h.symm.trans hZ.symm)
    obtain ⟨ρ, -, ερ, hερ, -, hρt, -, -⟩ := Class.mk_eq_mk_iff.1 (h₁.trans hW.symm)
    obtain ⟨⟨⟨hj₁, hj₂⟩, ⟨hi₁, -⟩, ⟨hcov, heq⟩, -⟩, -, ⟨ε, hε, ht⟩, -⟩ := id hg
    obtain ⟨q, hq' | ⟨t, rfl⟩, hqw⟩ := exists_mem_or_seam
      (a := fun p => W₁.targetCollar (halfLineMk 0, p)) hj₁ hj₂ hi₁ hcov
      (fun p q => (heq p q).1) (P := (∅ : Set W₁.carrier))
      (Q := range fun p => W₂.targetCollar (halfLineMk 0, p)) (fun z => by
        obtain ⟨s, hsz⟩ := (ends (φ.symm z)).2
        refine ⟨_, Or.inr ⟨_, ⟨s, rfl⟩, ht (halfLineMk 0, s) (h0.trans_lt hε)⟩, ?_⟩
        rw [← hφt (halfLineMk 0, s) (h0.trans_lt hεφ)]
        simpa using φ.continuous.image_connectedComponent_subset _ ⟨_, hsz, rfl⟩) (ρ.symm w)
    · exact absurd hq' (Set.notMem_empty _)
    · refine ⟨t, ?_⟩
      rw [← hρt (halfLineMk 0, t) (h0.trans_lt hερ)]
      simpa using ρ.continuous.image_connectedComponent_subset _ ⟨_, hqw, rfl⟩

/-- A space covered by a connected piece and a piece each component of which meets it is
connected. -/
theorem connectedSpace_of_cover {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [ConnectedSpace B] {a : A → X} {b : B → X} (ha : Continuous a)
    (hb : Continuous b) (hcov : range a ∪ range b = univ)
    (h : ∀ w, ∃ w' ∈ connectedComponent w, a w' ∈ range b) : ConnectedSpace X := by
  have hB := isPreconnected_range hb
  obtain ⟨y⟩ := ‹ConnectedSpace B›.toNonempty
  have key : ∀ z, b y ∈ connectedComponent z := fun z => by
    rcases hcov.ge (mem_univ z) with ⟨w, rfl⟩ | hz
    · obtain ⟨w', hw', hw''⟩ := h w
      have h₁ : a w' ∈ connectedComponent (a w) :=
        ha.image_connectedComponent_subset w ⟨w', hw', rfl⟩
      rw [connectedComponent_eq h₁]
      exact hB.subset_connectedComponent hw'' (mem_range_self y)
    · exact hB.subset_connectedComponent hz (mem_range_self y)
  exact
    { toPreconnectedSpace := ⟨isPreconnected_of_forall_pair fun x _ z _ =>
        ⟨connectedComponent x, subset_univ _, _root_.mem_connectedComponent,
          (connectedComponent_eq (key x)).trans (connectedComponent_eq (key z)).symm ▸
            _root_.mem_connectedComponent, isPreconnected_connectedComponent⟩⟩
      toNonempty := ⟨b y⟩ }

/-- Composed after a class each component of which meets the target, a connected class stays
connected. -/
theorem IsConnectedClass.vcomp_left {a : Class S T} {c : Class T U} (hc : IsConnectedClass c)
    (ha : ∀ W, Class.mk W = a → ∀ w : W.carrier,
      ∃ t, W.targetCollar (halfLineMk 0, t) ∈ connectedComponent w) :
    IsConnectedClass (a.vcomp c) := by
  obtain ⟨W₁, W₂, Z, j₁, j₂, h₁, h₂, hZ, hg⟩ := Class.isVComp_vcomp a c
  obtain ⟨⟨⟨hj₁, hj₂⟩, -, ⟨hcov, heq⟩, -⟩, -⟩ := hg
  have := hc.connectedSpace h₂
  refine ⟨Z, hZ, connectedSpace_of_cover hj₁ hj₂ hcov fun w => ?_⟩
  obtain ⟨t, ht⟩ := ha W₁ h₁ w
  exact ⟨_, ht, _, ((heq _ _).2 ⟨t, rfl, rfl⟩).symm⟩

/-- Composed before a class each component of which meets the source, a connected class stays
connected. -/
theorem IsConnectedClass.vcomp_right {a : Class S T} {c : Class T U} (ha : IsConnectedClass a)
    (hc : ∀ W, Class.mk W = c → ∀ w : W.carrier,
      ∃ t, W.sourceCollar (halfLineMk 0, t) ∈ connectedComponent w) :
    IsConnectedClass (a.vcomp c) := by
  obtain ⟨W₁, W₂, Z, j₁, j₂, h₁, h₂, hZ, hg⟩ := Class.isVComp_vcomp a c
  obtain ⟨⟨⟨hj₁, hj₂⟩, -, ⟨hcov, heq⟩, -⟩, -⟩ := hg
  have := ha.connectedSpace h₁
  refine ⟨Z, hZ, connectedSpace_of_cover hj₂ hj₁ ((union_comm _ _).trans hcov) fun w => ?_⟩
  obtain ⟨t, ht⟩ := hc W₂ h₂ w
  exact ⟨_, ht, _, (heq _ _).2 ⟨t, rfl, rfl⟩⟩

/-- **An invertible class carries a connected end to a connected end.** -/
theorem connectedSpace_of_iso {e : Class S T} {e' : Class T S}
    (h : e.vcomp e' = Class.id S) (h' : e'.vcomp e = Class.id T) [ConnectedSpace T.carrier] :
    ConnectedSpace S.carrier := by
  have hconn : ∀ {A B : BordismB M N} (W : TwoBordism A B) [ConnectedSpace A.carrier],
      (∀ w : W.carrier, ∃ t, W.sourceCollar (halfLineMk 0, t) ∈ connectedComponent w) →
        ConnectedSpace W.carrier := fun {A B} W _ hW =>
    connectedSpace_of_cover (a := id) continuous_id
      (W.isLocalDiffeomorph_sourceCollar.contMDiff.continuous.comp (Continuous.prodMk_right _))
      (by simp) fun w => (hW w).elim fun t ht => ⟨_, ht, t, rfl⟩
  obtain ⟨W', hW'⟩ := Class.exists_rep e'
  have hc : IsConnectedClass e' :=
    ⟨W', hW', hconn W' fun w => (exists_collars_mem_component h' h hW' w).1⟩
  have hZ : IsConnectedClass (Class.id S) := h ▸ hc.vcomp_left
    fun W hW w => (exists_collars_mem_component h h' hW w).2
  have : ConnectedSpace (Icc (0 : ℝ) 1 × S.carrier) :=
    hZ.connectedSpace (X := TwoBordism.cylinder S) rfl
  exact Surjective.connectedSpace (f := fun z : Icc (0 : ℝ) 1 × S.carrier => z.2)
    (fun s => ⟨(⟨0, by simp⟩, s), rfl⟩) continuous_snd

/-- An invertible class carries an end with a point to one with a point. -/
theorem nonempty_of_iso {e : Class S T} {e' : Class T S}
    (h : e.vcomp e' = Class.id S) (h' : e'.vcomp e = Class.id T) [Nonempty T.carrier] :
    Nonempty S.carrier := by
  obtain ⟨W, hW⟩ := Class.exists_rep e
  exact (exists_collars_mem_component h h' hW
    (W.targetCollar (halfLineMk 0, Classical.arbitrary T.carrier))).1.elim fun s _ => ⟨s⟩

end BordismPresentation.Signature

namespace BordismB.MonoidalCells

open CategoryTheory Bicategory BordismPresentation.Signature

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  {K : MonoidalCells m M obj hom hom₂} {a b : M.carrier} {X Y : (BordismBicat m).carrier}
  {hx : obj a = X} {hy : obj b = Y} {f g : a ⟶ b} {f' g' : X ⟶ Y}

/-- The surface of a 1-morphism of the bordism bicategory. -/
abbrev surface {X Y : (BordismBicat m).carrier} (f : X ⟶ Y) :
    BordismB (Oriented.CobBicat.as X) (Oriented.CobBicat.as Y) := f

/-- A bordism compared with a connected one is connected. -/
theorem connectedSpace_of_cmp (i : K.bord hx hy f ≅ f')
    (h : ConnectedSpace (surface f').carrier) : ConnectedSpace (hom f).carrier := by
  have hf : ConnectedSpace (surface (K.bord hx hy f)).carrier :=
    connectedSpace_of_iso i.hom_inv_id i.inv_hom_id
  subst hx hy
  exact hf

/-- A bordism compared with one with a point has a point. -/
theorem nonempty_of_cmp (i : K.bord hx hy f ≅ f')
    (h : Nonempty (surface f').carrier) : Nonempty (hom f).carrier := by
  have hf : Nonempty (surface (K.bord hx hy f)).carrier :=
    nonempty_of_iso i.hom_inv_id i.inv_hom_id
  subst hx hy
  exact hf

/-- A 2-cell forwarded to a connected class with a point in one of its ends has a connected and
reached class. -/
theorem Forwards.exists_isReached {i : K.bord hx hy f ≅ f'} {j : K.bord hx hy g ≅ g'} {η : f ⟶ g}
    {η' : f' ⟶ g'} (h : K.Forwards hx hy i j η η') (hη : IsConnectedClass η')
    (hne : Nonempty ((surface f').carrier ⊕ (surface g').carrier)) :
    ∃ W : TwoBordism (hom f) (hom g), TwoBordism.Class.mk W = hom₂ η ∧ IsReached W ∧
      ConnectedSpace W.carrier := by
  have hne' : Nonempty ((hom f).carrier ⊕ (hom g).carrier) := by
    obtain ⟨z | z⟩ := hne
    · exact (nonempty_of_cmp i ⟨z⟩).map Sum.inl
    · exact (nonempty_of_cmp j ⟨z⟩).map Sum.inr
  have e : K.forget hx hy η = i.hom ≫ η' ≫ j.inv := by
    rw [← cancel_mono j.hom, Category.assoc, Category.assoc, j.inv_hom_id, Category.comp_id]
    exact h
  have hr : IsConnectedClass (η' ≫ j.inv) :=
    IsConnectedClass.vcomp_right (S := surface f') (T := surface g')
      (U := surface (K.bord hx hy g)) hη fun W hW w =>
        (exists_collars_mem_component j.inv_hom_id j.hom_inv_id hW w).1
  have hc : IsConnectedClass (K.forget hx hy η) := e ▸
    IsConnectedClass.vcomp_left (S := surface (K.bord hx hy f)) (T := surface f')
      (U := surface (K.bord hx hy g)) hr fun W hW w =>
        (exists_collars_mem_component i.hom_inv_id i.inv_hom_id hW w).2
  subst hx hy
  obtain ⟨W, hW, hWc⟩ : IsConnectedClass (S := hom f) (T := hom g) (hom₂ η) := hc
  refine ⟨W, hW, (TwoBordism.isReached_iff W).2 fun w => ?_, hWc⟩
  obtain ⟨z | z⟩ := hne'
  · exact ⟨_, Or.inl ⟨z, rfl⟩, PreconnectedSpace.connectedComponent_eq_univ w ▸ mem_univ _⟩
  · exact ⟨_, Or.inr ⟨z, rfl⟩, PreconnectedSpace.connectedComponent_eq_univ w ▸ mem_univ _⟩

end BordismB.MonoidalCells

namespace BordismPresentation.Signature

open CategoryTheory Bicategory BordismB BordismB.CSig BordismPresentation.Model
open RibbonGen₁ RibbonGen₂
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- A bordism with a circle among its ends in each component of a first piece, glued to a
connected one, is connected. -/
theorem connectedSpace_glue {M N P : ClosedOrientedManifold 1} (S : BordismB M N)
    (T : BordismB N P) [ConnectedSpace T.carrier]
    (h : ∀ w, ∃ y, S.outCollar (halfLineMk 0, y) ∈ connectedComponent w) :
    ConnectedSpace (glue S T).carrier :=
  connectedSpace_of_cover (continuous_glueInl S T) (continuous_glueInr S T)
    (isGluing_glue S T).range_union fun w => (h w).elim fun y hy =>
      ⟨_, hy, _, (((isGluing_glue S T).eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm⟩

/-- Each component of a disjoint union of connected bordisms with nonempty outgoing ends meets
that end. -/
theorem exists_outCollar_sum {M M' N N' : ClosedOrientedManifold 1} (S : BordismB M N)
    (S' : BordismB M' N') [ConnectedSpace S.carrier] [ConnectedSpace S'.carrier]
    [Nonempty N.carrier] [Nonempty N'.carrier] (w : (S.sum S').carrier) :
    ∃ y, (S.sum S').outCollar (halfLineMk 0, y) ∈ connectedComponent w := by
  rcases w with w | w
  · refine ⟨.inl (Classical.arbitrary _), continuous_inl.image_connectedComponent_subset w
      ⟨S.outCollar (halfLineMk 0, Classical.arbitrary _), ?_, rfl⟩⟩
    simp [PreconnectedSpace.connectedComponent_eq_univ]
  · refine ⟨.inr (Classical.arbitrary _), continuous_inr.image_connectedComponent_subset w
      ⟨S'.outCollar (halfLineMk 0, Classical.arbitrary _), ?_, rfl⟩⟩
    simp [PreconnectedSpace.connectedComponent_eq_univ]

/-- The class of a mapping cylinder of a connected bordism is connected. -/
theorem IsConnectedClass.of_isMappingCylinder {M N : ClosedOrientedManifold 1}
    {S T : BordismB M N} {c : TwoBordism.Class S T} (hS : ConnectedSpace S.carrier)
    {ψ : S.carrier → T.carrier} (h : c.IsMappingCylinder ψ) : IsConnectedClass c := by
  obtain ⟨P, -, rfl⟩ := h.exists_eq_ofDiffeo
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
  exact ⟨_, rfl, show ConnectedSpace (Icc (0 : ℝ) 1 × S.carrier) from inferInstance⟩

/-- A class presented by a map of the product with the segment of a connected bordism is
connected. -/
theorem IsConnectedClass.of_surjective {M N M' N' : ClosedOrientedManifold 1}
    {A B : BordismB M N} {S : BordismB M' N'} [ConnectedSpace S.carrier] {W : TwoBordism A B}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hc : Continuous q) (hs : Surjective q)
    {c : TwoBordism.Class A B} (h : TwoBordism.Class.mk W = c) : IsConnectedClass c := by
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
  exact ⟨W, h, hs.connectedSpace hc⟩

/-- The reversal of a connected class is connected. -/
theorem IsConnectedClass.reverse {M N : ClosedOrientedManifold 1} {A B : BordismB M N}
    {c : TwoBordism.Class A B} (h : IsConnectedClass c) :
    IsConnectedClass (classTimeReverse c) := by
  obtain ⟨V, rfl, hV⟩ := h
  exact ⟨timeReverse V, (classTimeReverse_mk V).symm, hV⟩

variable {I : BuildInput} (hI : I.IsCircleInput)
include hI

/-- The surfaces of the input are connected. -/
theorem connectedSpace_input :
    ConnectedSpace (MonoidalCells.surface I.mul).carrier ∧
      ConnectedSpace (MonoidalCells.surface I.unit).carrier := by
  obtain ⟨ι, κ, ⟨-, -, W, ι₀, hW, hWW, -⟩, ⟨-, -, D, κ₀, hD, hDD, -⟩, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hDD
  exact ⟨hW.connectedSpace, hD.connectedSpace⟩

/-- The surfaces of the generating 1-morphisms of the built data are connected. -/
theorem connectedSpace_dataHom {a b : FreeMonoidalCategory PUnit.{1}} (e : RibbonGen₁.{0} a b) :
    ConnectedSpace (MonoidalCells.surface (dataHom I.data e)).carrier := by
  obtain ⟨hm, hu⟩ := connectedSpace_input hI
  cases e
  exacts [hm, hm, hu, hu]

/-- The classes of the generating 2-morphisms of the built data are connected, with a point in
one of their ends. -/
theorem isConnectedClass_dataHom₂ {a b : FreeMonoidalCategory PUnit.{1}}
    {f g : BinarySentence RibbonGen₁.{0} a b} (x : RibbonGen₂ f g) :
    IsConnectedClass (dataHom₂ I.data x) ∧
      Nonempty ((MonoidalCells.surface ((BordismBicat 1).evalSentence (fun _ => I.data.obj)
          (fun e => dataHom I.data e) f)).carrier ⊕
        (MonoidalCells.surface ((BordismBicat 1).evalSentence (fun _ => I.data.obj)
          (fun e => dataHom I.data e) g)).carrier) := by
  obtain ⟨hm, hu⟩ := connectedSpace_input hI
  obtain ⟨ι, κ, -, -, σ, δ, -, -, ⟨_, _, ⟨ψa, pa, -⟩, -⟩, ⟨_, _, ⟨ψl, pl, -⟩, -⟩,
    ⟨_, _, ⟨ψr, pr, -⟩, -⟩, ⟨_, _, ψb, -, pb, -⟩, ψt, pt, -⟩ := hI.circleCells
  obtain ⟨W₁, q₁, e₁, h₁⟩ := hI.eta
  obtain ⟨W₂, q₂, e₂, h₂⟩ := hI.epsilon
  obtain ⟨W₃, q₃, e₃, h₃⟩ := hI.nu
  obtain ⟨W₄, q₄, e₄, h₄⟩ := hI.mu
  have hcirc : ConnectedSpace circle.carrier := connectedSpace_circle
  let mul := MonoidalCells.surface I.mul
  let unit := MonoidalCells.surface I.unit
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
  have hcyl : ConnectedSpace (BordismB.cylinder circle).carrier :=
    (cylinderDiffeomorph circle).symm.surjective.connectedSpace
      (cylinderDiffeomorph circle).symm.continuous
  have h12 : ConnectedSpace (glue (BordismB.sum mul (BordismB.cylinder circle)) mul).carrier :=
    connectedSpace_glue _ _ (exists_outCollar_sum _ _)
  have h13 : ConnectedSpace (glue (BordismB.sum unit (BordismB.cylinder circle)) mul).carrier :=
    connectedSpace_glue _ _ (exists_outCollar_sum _ _)
  have h31 : ConnectedSpace (glue (BordismB.sum (BordismB.cylinder circle) unit) mul).carrier :=
    connectedSpace_glue _ _ (exists_outCollar_sum _ _)
  obtain ⟨w⟩ := hm.toNonempty
  obtain ⟨d⟩ := hu.toNonempty
  obtain ⟨z⟩ := hcyl.toNonempty
  cases x with
  | alpha => exact ⟨.of_isMappingCylinder h12 pa, ⟨.inl (glueR _ _ w)⟩⟩
  | lam => exact ⟨.of_isMappingCylinder h13 pl, ⟨.inl (glueR _ _ w)⟩⟩
  | rho => exact ⟨.of_isMappingCylinder h31 pr, ⟨.inl (glueR _ _ w)⟩⟩
  | beta => exact ⟨.of_isMappingCylinder hm pb, ⟨.inl w⟩⟩
  | theta => exact ⟨.of_isMappingCylinder hcyl pt, ⟨.inl z⟩⟩
  | alphaInv => exact ⟨(congrArg IsConnectedClass hI.rev_assoc).mp
      (IsConnectedClass.of_isMappingCylinder h12 pa).reverse, ⟨.inr (glueR _ _ w)⟩⟩
  | lamInv => exact ⟨(congrArg IsConnectedClass (cellReverse_of_isMappingCylinder _ pl)).mp
      (IsConnectedClass.of_isMappingCylinder h13 pl).reverse, ⟨.inr (glueR _ _ w)⟩⟩
  | rhoInv => exact ⟨(congrArg IsConnectedClass (cellReverse_of_isMappingCylinder _ pr)).mp
      (IsConnectedClass.of_isMappingCylinder h31 pr).reverse, ⟨.inr (glueR _ _ w)⟩⟩
  | betaInv => exact ⟨(congrArg IsConnectedClass (cellReverse_of_isMappingCylinder _ pb)).mp
      (IsConnectedClass.of_isMappingCylinder hm pb).reverse, ⟨.inr w⟩⟩
  | thetaInv => exact ⟨(congrArg IsConnectedClass hI.rev_twist).mp
      (IsConnectedClass.of_isMappingCylinder hcyl pt).reverse, ⟨.inl z⟩⟩
  | eta => exact ⟨.of_surjective h₁.continuous h₁.surjective e₁, ⟨.inr (glueL _ _ w)⟩⟩
  | epsilon => exact ⟨.of_surjective h₂.continuous h₂.surjective e₂, ⟨.inr z⟩⟩
  | etaDagger => exact ⟨(IsConnectedClass.of_surjective h₁.continuous h₁.surjective e₁).reverse,
      ⟨.inl (glueL _ _ w)⟩⟩
  | epsilonDagger => exact ⟨(IsConnectedClass.of_surjective h₂.continuous h₂.surjective e₂).reverse,
      ⟨.inl z⟩⟩
  | nu => exact ⟨.of_surjective h₃.continuous h₃.surjective e₃, ⟨.inr (glueL _ _ d)⟩⟩
  | mu => exact ⟨.of_surjective h₄.continuous h₄.surjective e₄, ⟨.inr z⟩⟩
  | nuDagger => exact ⟨(IsConnectedClass.of_surjective h₃.continuous h₃.surjective e₃).reverse,
      ⟨.inl (glueL _ _ d)⟩⟩
  | muDagger => exact ⟨(IsConnectedClass.of_surjective h₄.continuous h₄.surjective e₄).reverse,
      ⟨.inl z⟩⟩

section Model

variable {B : Bordism.ComponentwiseSignatureBordismBicategory}
  {ψ : braidedPresentation.{0}.Model B.toSymMonBicat}
  (ho : ∀ x, (B.obj (ψ.obj x)).manifold = I.data.obj)
  (hv : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (e : RibbonGen₁.{0} a b),
    B.cells.bord (B.cells.obj_evalWord ho a) (B.cells.obj_evalWord ho b) (ψ.hom e) ≅
      dataHom I.data e)

omit hI in
include ho in
/-- The manifold of the circle object is connected. -/
theorem connectedSpace_manifold (x : PUnit) :
    ConnectedSpace (B.obj (ψ.obj x)).manifold.carrier :=
  ho x ▸ connectedSpace_circle

include hv in
/-- The surfaces of the generating 1-morphisms are connected. -/
theorem connectedSpace_generator {a b : FreeMonoidalCategory PUnit.{1}}
    (e : RibbonGen₁.{0} a b) :
    ConnectedSpace (B.hom (ψ.sentence (.word (.gen e)))).bordism.carrier :=
  MonoidalCells.connectedSpace_of_cmp (hv e) (connectedSpace_dataHom hI e)

include hv in
/-- Each component of the surface of a generating 1-morphism meets an end. -/
theorem exists_inPoint_or_outPoint {a b : FreeMonoidalCategory PUnit.{1}}
    (e : RibbonGen₁.{0} a b) (p : (B.hom (ψ.sentence (.word (.gen e)))).bordism.carrier) :
    (∃ q, inPoint (B.hom (ψ.sentence (.word (.gen e)))) q ∈ connectedComponent p) ∨
      ∃ q, outPoint (B.hom (ψ.sentence (.word (.gen e)))) q ∈ connectedComponent p := by
  have := connectedSpace_generator hI ho hv e
  obtain ⟨z⟩ : Nonempty (B.obj (ψ.word (.of ⟨⟩))).manifold.carrier :=
    (connectedSpace_manifold ho ⟨⟩).toNonempty
  have huniv := PreconnectedSpace.connectedComponent_eq_univ p
  cases e
  exacts [.inr ⟨z, huniv ▸ mem_univ _⟩, .inl ⟨z, huniv ▸ mem_univ _⟩,
    .inr ⟨z, huniv ▸ mem_univ _⟩, .inl ⟨z, huniv ▸ mem_univ _⟩]

/-- **The classes of the generating 2-morphisms are connected and reached.** -/
theorem exists_isReached_generator
    (ht : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
      (x : RibbonGen₂ f g), B.cells.Forwards (B.cells.obj_evalWord ho a)
        (B.cells.obj_evalWord ho b) (B.cells.sentenceCmp ho hv f) (B.cells.sentenceCmp ho hv g)
        (ψ.hom₂ x) (dataHom₂ I.data x))
    {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
    (x : RibbonGen₂ f g) :
    ∃ X, TwoBordism.Class.mk X =
        (B.hom₂ (ψ.paragraph (.single (.word (.gen x))))).bordismClass ∧
      IsReached X ∧ ConnectedSpace X.carrier :=
  (ht x).exists_isReached (isConnectedClass_dataHom₂ hI x).1 (isConnectedClass_dataHom₂ hI x).2

end Model

end BordismPresentation.Signature
