/-
Cells attached to a cylinder on the source of a bordism between bordisms.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassGlue
import Canon.Lemmas.BordismPresentation.Generation.Handle.Basic
import Canon.Lemmas.BordismPresentation.Generation.Handle.Belt
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Pinch
import Canon.Lemmas.BordismPresentation.Generation.Translation.Cobordism

/-!
# Cells attached to a slab

A slab of a bordism between bordisms is a cylinder on its source whose walls are the two sides,
read with the heights of the segment.  A class has a cell when one of its bordisms is the union of
a slab and of a cell attached to the top of the slab.  Horizontal composition with identity
classes and composition with mapping cylinders before keep cells, and a bordism of closed surfaces
whose translation has the cells of handles is a handle.

## Main definitions

* `BordismPresentation.Generation.IsSlab V c`: the cylinder on the source.
* `BordismPresentation.Generation.IsCell V A g c b`: the cell `b` attached along `A` by `g`.
* `BordismPresentation.Generation.HasCell a A g`: a bordism in the class `a` is a slab with a
  cell.
* `BordismPresentation.Generation.HasMarkedCell a A g B₀ C`: the same, the part `B₀` of the cell
  being the set `C` of the target.
* `BordismPresentation.Generation.handleEnds`, `footMap`: the ends of the solid cylinder and the
  attaching map of two planes.

## Main results

* `HasCell.hglue_id_right`, `HasCell.hglue_id_left`, `HasCell.ofDiffeo_vcomp`,
  `HasCell.vcomp_ofDiffeo`: the operations.
* `HasMarkedCell.hglue_id_right`, `HasMarkedCell.hglue_id_left`,
  `HasMarkedCell.ofDiffeo_vcomp`, `HasMarkedCell.vcomp_ofDiffeo`: the operations, with the mark.
* `isZeroHandle_of_hasCell`, `isOneHandle_of_hasCell`, `hasBelt_of_hasMarkedCell`,
  `hasBelt_of_hasMarkedCell_conj`: the handles.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric BordismB BordismB.TwoBordism
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Generation

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

private theorem coord_zero_lt {r : ℝ} (hr : 0 < r) : (halfLineMk 0).1 0 < r := by
  show Manifold.halfLineCoord (halfLineMk 0) < r
  rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl]

section Definitions

variable {S T : BordismB M N}

/-- A slab: an embedded cylinder on the source whose walls are the two sides, height by
height. -/
structure IsSlab (V : TwoBordism S T) (c : S.carrier × I → V.carrier) : Prop where
  /-- The slab is continuous. -/
  continuous : Continuous c
  /-- The slab is embedded. -/
  injective : Injective c
  /-- The bottom of the slab is the source. -/
  apply_zero : ∀ p, c (p, 0) = V.sourceCollar (halfLineMk 0, p)
  /-- The wall over the incoming end is that side. -/
  inSide : ∀ u x, c (S.inCollar (halfLineMk 0, x), u) =
    V.inCollar (halfLineMk 0, (cylinderDiffeomorph M).symm (u, x))
  /-- The wall over the outgoing end is that side. -/
  outSide : ∀ u y, c (S.outCollar (halfLineMk 0, y), u) =
    V.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (u, y))

/-- The bordism consists of the slab `c` and of the cell `b`, which meets it only along `A`, in
the top of the slab, by `g`. -/
structure IsCell {B : Type*} [TopologicalSpace B] (V : TwoBordism S T) (A : Set B)
    (g : A → S.carrier) (c : S.carrier × I → V.carrier) (b : B → V.carrier) : Prop where
  /-- The cell is continuous. -/
  continuous : Continuous b
  /-- The cell is embedded. -/
  injective : Injective b
  /-- The slab and the cell cover the bordism. -/
  cover : range c ∪ range b = univ
  /-- The cell is attached to the top of the slab by `g`. -/
  attach : ∀ a : A, b a = c (g a, 1)
  /-- The cell meets the slab only along `A`. -/
  mem : ∀ x, b x ∈ range c → x ∈ A

/-- Some bordism in the class is a slab with a cell attached along `A` by `g`. -/
def HasCell {B : Type*} [TopologicalSpace B] (a : Class S T) (A : Set B) (g : A → S.carrier) :
    Prop :=
  ∃ (V : TwoBordism S T) (c : S.carrier × I → V.carrier) (b : B → V.carrier),
    Class.mk V = a ∧ IsSlab V c ∧ IsCell V A g c b

/-- Some bordism in the class is a slab with a cell attached along `A` by `g`, the part `B₀` of
the cell being the set `C` of the target. -/
def HasMarkedCell {B : Type*} [TopologicalSpace B] (a : Class S T) (A : Set B) (g : A → S.carrier)
    (B₀ : Set B) (C : Set T.carrier) : Prop :=
  ∃ (V : TwoBordism S T) (c : S.carrier × I → V.carrier) (b : B → V.carrier),
    Class.mk V = a ∧ IsSlab V c ∧ IsCell V A g c b ∧
      b '' B₀ = (fun p => V.targetCollar (halfLineMk 0, p)) '' C

/-- A marked cell is a cell. -/
theorem HasMarkedCell.hasCell {B : Type*} [TopologicalSpace B] {a : Class S T} {A : Set B}
    {g : A → S.carrier} {B₀ : Set B} {C : Set T.carrier} (h : HasMarkedCell a A g B₀ C) :
    HasCell a A g :=
  let ⟨V, c, b, e, hc, hb, _⟩ := h
  ⟨V, c, b, e, hc, hb⟩

/-- A cell is a cell with the empty mark. -/
theorem HasCell.marked {B : Type*} [TopologicalSpace B] {a : Class S T} {A : Set B}
    {g : A → S.carrier} (h : HasCell a A g) : HasMarkedCell a A g ∅ ∅ :=
  let ⟨V, c, b, e, hc, hb⟩ := h
  ⟨V, c, b, e, hc, hb, by rw [image_empty, image_empty]⟩

end Definitions

variable {B : Type*} [TopologicalSpace B] {A B₀ : Set B} {S T : BordismB M N}
  {S' T' : BordismB N P}

/-- A slab is carried by an equivalence, which respects the target. -/
theorem IsSlab.exists_of_equiv {V V' : TwoBordism S T} {c : S.carrier × I → V.carrier}
    (hc : IsSlab V c) (h : V.Equiv V') :
    ∃ ψ : V.carrier ≃ₜ V'.carrier, IsSlab V' (ψ ∘ c) ∧
      ∀ p, ψ (V.targetCollar (halfLineMk 0, p)) = V'.targetCollar (halfLineMk 0, p) := by
  obtain ⟨ψ, -, ε, hε, hs, ht, hi, ho⟩ := h
  refine ⟨ψ.toHomeomorph, ⟨ψ.toHomeomorph.continuous.comp hc.continuous,
    ψ.injective.comp hc.injective, fun p => ?_, fun u x => ?_, fun u y => ?_⟩,
    fun p => ht _ (coord_zero_lt hε)⟩
  · exact (congrArg ψ (hc.apply_zero p)).trans (hs _ (coord_zero_lt hε))
  · exact (congrArg ψ (hc.inSide u x)).trans (hi _ (coord_zero_lt hε))
  · exact (congrArg ψ (hc.outSide u y)).trans (ho _ (coord_zero_lt hε))

/-- Every bordism of the class of a cylinder is a slab. -/
theorem exists_slab_of_id {V : TwoBordism S S} (h : Class.mk V = Class.id S) :
    ∃ c, IsSlab V c ∧ Surjective c := by
  have h0 : ∀ p : S.carrier,
      (TwoBordism.cylinder S).sourceCollar (halfLineMk 0, p) = ((0 : I), p) := fun p => by
    refine Prod.ext (Subtype.ext ?_) rfl
    show ((cylinderInCollar S.carrier (halfLineMk 0, p)).1 : ℝ) = 0
    rw [cylinderInCollar_fst, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    simp [collarProfile]
  have hc : IsSlab (TwoBordism.cylinder S) fun q => (q.2, q.1) := by
    refine ⟨continuous_snd.prodMk continuous_fst, fun a b e => Prod.ext (congrArg Prod.snd e :)
      (congrArg Prod.fst e :), fun p => (h0 p).symm, fun u x => ?_, fun u y => ?_⟩
    · show (u, S.inCollar (halfLineMk 0, x)) = sideCollar S.inCollar
        (halfLineMk 0, cylinderDiffeomorph M ((cylinderDiffeomorph M).symm (u, x)))
      rw [Diffeomorph.apply_symm_apply]; rfl
    · show (u, S.outCollar (halfLineMk 0, y)) = sideCollar S.outCollar
        (halfLineMk 0, cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (u, y)))
      rw [Diffeomorph.apply_symm_apply]; rfl
  obtain ⟨ψ, hψ, -⟩ := hc.exists_of_equiv (Class.mk_eq_mk_iff.1 h.symm)
  exact ⟨_, hψ, ψ.surjective.comp fun q => ⟨(q.2, q.1), rfl⟩⟩

/-- The slabs of the two pieces of a horizontal gluing make a slab of the gluing. -/
theorem IsSlab.exists_glue {W : TwoBordism S T} {W' : TwoBordism S' T'}
    {X : TwoBordism (glue S S') (glue T T')} {j : W.carrier → X.carrier}
    {j' : W'.carrier → X.carrier}
    (hX : IsHorizontalGluing W W' X (glueL S S') (glueR S S') (glueL T T') (glueR T T') j j')
    {c : S.carrier × I → W.carrier} {c' : S'.carrier × I → W'.carrier}
    (hc : IsSlab W c) (hc' : IsSlab W' c') :
    ∃ d, IsSlab X d ∧ range d = j '' range c ∪ j' '' range c' ∧
      (∀ p τ, d (glueL S S' p, τ) = j (c (p, τ))) ∧
        ∀ p τ, d (glueR S S' p, τ) = j' (c' (p, τ)) := by
  obtain ⟨hA, -, ⟨⟨hjc, hjc'⟩, ⟨hji, hji'⟩, ⟨-, hmeet⟩, -⟩, ⟨ε₁, hε₁, hin⟩, ⟨ε₂, hε₂, hout⟩,
    ⟨ε₃, hε₃, hsrc⟩, -⟩ := hX
  let f : (S.carrier × I) ⊕ (S'.carrier × I) → (glue S S').carrier × I :=
    Sum.elim (fun q => (glueL S S' q.1, q.2)) fun q => (glueR S S' q.1, q.2)
  let g : (S.carrier × I) ⊕ (S'.carrier × I) → X.carrier := Sum.elim (j ∘ c) (j' ∘ c')
  have hfc : Continuous f :=
    ((hA.continuous_left.comp continuous_fst).prodMk continuous_snd).sumElim
      ((hA.continuous_right.comp continuous_fst).prodMk continuous_snd)
  have hfs : Surjective f := fun ⟨x, τ⟩ => by
    rcases hA.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [⟨.inl (w, τ), rfl⟩, ⟨.inr (w, τ), rfl⟩]
  have hlr : ∀ (a : S.carrier × I) (a' : S'.carrier × I),
      f (.inl a) = f (.inr a') ↔ g (.inl a) = g (.inr a') := by
    rintro ⟨p, τ⟩ ⟨p', τ'⟩
    show (glueL S S' p, τ) = (glueR S S' p', τ') ↔ j (c (p, τ)) = j' (c' (p', τ'))
    rw [Prod.mk.injEq, hA.eq_iff, hmeet]
    constructor
    · rintro ⟨⟨y, rfl, rfl⟩, rfl⟩
      exact ⟨_, hc.outSide τ y, hc'.inSide τ y⟩
    · rintro ⟨z, h₁, h₂⟩
      obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph N).symm.surjective z
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hc.injective (h₁.trans (hc.outSide u y).symm))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hc'.injective (h₂.trans (hc'.inSide _ y).symm))
      exact ⟨⟨y, rfl, rfl⟩, rfl⟩
  have hker : ∀ s t, f s = f t ↔ g s = g t := by
    rintro (a | a) (a' | a')
    · refine ⟨fun h => ?_, fun h => congrArg (f ∘ Sum.inl) (hc.injective (hji h))⟩
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact congrArg (j ∘ c) (Prod.ext (hA.injective_left h₁) h₂)
    · exact hlr a a'
    · exact eq_comm.trans ((hlr a' a).trans eq_comm)
    · refine ⟨fun h => ?_, fun h => congrArg (f ∘ Sum.inr) (hc'.injective (hji' h))⟩
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact congrArg (j' ∘ c') (Prod.ext (hA.injective_right h₁) h₂)
  obtain ⟨d, hdi, hd, hdr⟩ :=
    exists_descend hfc hfs ((hjc.comp hc.continuous).sumElim (hjc'.comp hc'.continuous)) hker
  have hL : ∀ p τ, d (glueL S S' p, τ) = j (c (p, τ)) := fun p τ => hd (.inl (p, τ))
  have hR : ∀ p τ, d (glueR S S' p, τ) = j' (c' (p, τ)) := fun p τ => hd (.inr (p, τ))
  refine ⟨d, ⟨d.continuous, hdi, fun x => ?_, fun u x => ?_, fun u y => ?_⟩, ?_, hL, hR⟩
  · rcases hA.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hL, hc.apply_zero]; exact (hsrc _ (coord_zero_lt hε₃)).1 w
    · rw [hR, hc'.apply_zero]; exact (hsrc _ (coord_zero_lt hε₃)).2 w
  · exact (hL _ u).trans ((congrArg j (hc.inSide u x)).trans (hin _ (coord_zero_lt hε₁)))
  · exact (hR _ u).trans ((congrArg j' (hc'.outSide u y)).trans (hout _ (coord_zero_lt hε₂)))
  · rw [hdr, Set.Sum.elim_range, range_comp, range_comp]

/-- A class with a marked cell keeps it under composition with the mapping cylinder of an
isomorphism before. -/
theorem HasMarkedCell.ofDiffeo_vcomp {a : Class S T} {g : A → S.carrier} {C : Set T.carrier}
    (h : HasMarkedCell a A g B₀ C) {R : BordismB M N} (p : CollarDiffeo R S) :
    HasMarkedCell (Class.vcomp (Class.ofDiffeo p) a) A (fun x => p.symm (g x)) B₀ C := by
  obtain ⟨V, c, b, rfl, hc, hb, hC⟩ := h
  obtain ⟨ε₁, hε₁, hpin⟩ := p.inCollar
  obtain ⟨ε₂, hε₂, hpout⟩ := p.outCollar
  let c' : R.carrier × I →
      (V.relabelSource p.toDiffeomorph p.preserves p.inCollar p.outCollar).carrier :=
    fun q => c (p q.1, q.2)
  have hr : range c' = range c := (p.toDiffeomorph.surjective.prodMap surjective_id).range_comp c
  refine ⟨V.relabelSource p.toDiffeomorph p.preserves p.inCollar p.outCollar, c', b,
    Class.mk_relabelSource V p, ⟨?_, fun q q' e => ?_, fun x => hc.apply_zero (p x),
      fun u x => ?_, fun u y => ?_⟩, ⟨hb.continuous, hb.injective, ?_, fun x => ?_, ?_⟩, hC⟩
  · exact hc.continuous.comp
      ((p.toDiffeomorph.continuous.comp continuous_fst).prodMk continuous_snd)
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hc.injective e)
    exact Prod.ext (p.toDiffeomorph.injective h₁) h₂
  · exact (congrArg (fun z => c (z, u)) (hpin _ (coord_zero_lt hε₁))).trans (hc.inSide u x)
  · exact (congrArg (fun z => c (z, u)) (hpout _ (coord_zero_lt hε₂))).trans (hc.outSide u y)
  · exact (congrArg (· ∪ range b) hr).trans hb.cover
  · exact (hb.attach x).trans
      (congrArg (fun z => c (z, 1)) (p.toDiffeomorph.apply_symm_apply (g x)).symm)
  · exact fun x hx => hb.mem x (hr ▸ hx)

/-- A class with a marked cell keeps it under composition with the mapping cylinder of an
isomorphism afterwards, which carries the mark. -/
theorem HasMarkedCell.vcomp_ofDiffeo {a : Class S T} {g : A → S.carrier} {C : Set T.carrier}
    (h : HasMarkedCell a A g B₀ C) {U : BordismB M N} (q : CollarDiffeo T U) :
    HasMarkedCell (Class.vcomp a (Class.ofDiffeo q)) A g B₀ ((fun p => q p) '' C) := by
  obtain ⟨V, c, b, rfl, hc, hb, hC⟩ := h
  refine ⟨V.relabelTarget q.toDiffeomorph q.preserves q.inCollar q.outCollar, c, b,
    Class.mk_relabelTarget V q, ⟨hc.continuous, hc.injective, hc.apply_zero, hc.inSide,
      hc.outSide⟩, ⟨hb.continuous, hb.injective, hb.cover, hb.attach, hb.mem⟩, ?_⟩
  rw [image_image]
  exact hC.trans (image_congr fun p _ =>
    congrArg (fun z => V.targetCollar (halfLineMk 0, z)) (q.toDiffeomorph.symm_apply_apply p).symm)

/-- A class with a marked cell keeps it under horizontal composition with an identity on the
right. -/
theorem HasMarkedCell.hglue_id_right {a : Class S T} {g : A → S.carrier} {C : Set T.carrier}
    (h : HasMarkedCell a A g B₀ C) (U : BordismB N P) :
    HasMarkedCell (Class.hglue a (Class.id U)) A (fun x => glueL S U (g x)) B₀
      (glueL T U '' C) := by
  obtain ⟨V, c, b, rfl, hc, hb, hC⟩ := h
  obtain ⟨W, W', X, j, j', hW, hW', hX', hX⟩ := Class.isHComp_hglue (Class.mk V) (Class.id U)
  obtain ⟨ψ, hcW, hψt⟩ := hc.exists_of_equiv (Class.mk_eq_mk_iff.1 hW.symm)
  obtain ⟨c', hc', hcs'⟩ := exists_slab_of_id hW'
  obtain ⟨d, hd, hdr, hL, -⟩ := IsSlab.exists_glue hX hcW hc'
  obtain ⟨-, -, ⟨⟨hjc, -⟩, ⟨hji, -⟩, ⟨hcov, hmeet⟩, -⟩, -, -, -, ε, hε, htar⟩ := hX
  rw [hcs'.range_eq, image_univ, range_comp] at hdr
  refine ⟨X, d, j ∘ ψ ∘ b, hX', hd,
    ⟨hjc.comp (ψ.continuous.comp hb.continuous), hji.comp (ψ.injective.comp hb.injective),
      ?_, fun x => (congrArg (j ∘ ψ) (hb.attach x)).trans (hL _ _).symm, fun x hx => ?_⟩, ?_⟩
  · rw [hdr, range_comp j, range_comp ψ, union_right_comm, ← image_union, ← image_union, hb.cover,
      image_univ, ψ.surjective.range_eq, image_univ, hcov]
  · rw [hdr] at hx
    rcases hx with ⟨w, hw, e⟩ | ⟨w, e⟩
    · obtain rfl : w = ψ (b x) := hji e
      exact hb.mem x (ψ.injective.mem_set_image.1 (range_comp ψ c ▸ hw))
    · obtain ⟨z, h₁, -⟩ := (hmeet _ w).1 e.symm
      obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph N).symm.surjective z
      refine hb.mem x ⟨(S.outCollar (halfLineMk 0, y), u), ψ.injective ?_⟩
      exact (hcW.outSide u y).trans h₁.symm
  · rw [image_comp, image_comp, hC, image_image, image_image, image_image]
    exact image_congr fun p _ =>
      (congrArg j (hψt p)).trans ((htar _ (coord_zero_lt hε)).1 p)

/-- A class with a marked cell keeps it under horizontal composition with an identity on the
left. -/
theorem HasMarkedCell.hglue_id_left {a : Class S' T'} {g : A → S'.carrier} {C : Set T'.carrier}
    (h : HasMarkedCell a A g B₀ C) (U : BordismB M N) :
    HasMarkedCell (Class.hglue (Class.id U) a) A (fun x => glueR U S' (g x)) B₀
      (glueR U T' '' C) := by
  obtain ⟨V, c, b, rfl, hc, hb, hC⟩ := h
  obtain ⟨W, W', X, j, j', hW, hW', hX', hX⟩ := Class.isHComp_hglue (Class.id U) (Class.mk V)
  obtain ⟨ψ, hcW, hψt⟩ := hc.exists_of_equiv (Class.mk_eq_mk_iff.1 hW'.symm)
  obtain ⟨c', hc', hcs'⟩ := exists_slab_of_id hW
  obtain ⟨d, hd, hdr, -, hR⟩ := IsSlab.exists_glue hX hc' hcW
  obtain ⟨-, -, ⟨⟨-, hjc⟩, ⟨-, hji⟩, ⟨hcov, hmeet⟩, -⟩, -, -, -, ε, hε, htar⟩ := hX
  rw [hcs'.range_eq, image_univ, range_comp] at hdr
  refine ⟨X, d, j' ∘ ψ ∘ b, hX', hd,
    ⟨hjc.comp (ψ.continuous.comp hb.continuous), hji.comp (ψ.injective.comp hb.injective),
      ?_, fun x => (congrArg (j' ∘ ψ) (hb.attach x)).trans (hR _ _).symm, fun x hx => ?_⟩, ?_⟩
  · rw [hdr, range_comp j', range_comp ψ, union_assoc, ← image_union, ← image_union, hb.cover,
      image_univ, ψ.surjective.range_eq, image_univ, hcov]
  · rw [hdr] at hx
    rcases hx with ⟨w, e⟩ | ⟨w, hw, e⟩
    · obtain ⟨z, -, h₂⟩ := (hmeet w _).1 e
      obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph N).symm.surjective z
      refine hb.mem x ⟨(S'.inCollar (halfLineMk 0, y), u), ψ.injective ?_⟩
      exact (hcW.inSide u y).trans h₂.symm
    · obtain rfl : w = ψ (b x) := hji e
      exact hb.mem x (ψ.injective.mem_set_image.1 (range_comp ψ c ▸ hw))
  · rw [image_comp, image_comp, hC, image_image, image_image, image_image]
    exact image_congr fun p _ =>
      (congrArg j' (hψt p)).trans ((htar _ (coord_zero_lt hε)).2 p)

/-- A class with a cell keeps it under composition with the mapping cylinder of an isomorphism
before. -/
theorem HasCell.ofDiffeo_vcomp {a : Class S T} {g : A → S.carrier} (h : HasCell a A g)
    {R : BordismB M N} (p : CollarDiffeo R S) :
    HasCell (Class.vcomp (Class.ofDiffeo p) a) A fun x => p.symm (g x) :=
  (h.marked.ofDiffeo_vcomp p).hasCell

/-- A class with a cell keeps it under composition with the mapping cylinder of an isomorphism
afterwards. -/
theorem HasCell.vcomp_ofDiffeo {a : Class S T} {g : A → S.carrier} (h : HasCell a A g)
    {U : BordismB M N} (q : CollarDiffeo T U) :
    HasCell (Class.vcomp a (Class.ofDiffeo q)) A g :=
  (h.marked.vcomp_ofDiffeo q).hasCell

/-- A class with a cell keeps it under horizontal composition with an identity on the right. -/
theorem HasCell.hglue_id_right {a : Class S T} {g : A → S.carrier} (h : HasCell a A g)
    (U : BordismB N P) : HasCell (Class.hglue a (Class.id U)) A fun x => glueL S U (g x) :=
  (h.marked.hglue_id_right U).hasCell

/-- A class with a cell keeps it under horizontal composition with an identity on the left. -/
theorem HasCell.hglue_id_left {a : Class S' T'} {g : A → S'.carrier} (h : HasCell a A g)
    (U : BordismB M N) : HasCell (Class.hglue (Class.id U) a) A fun x => glueR U S' (g x) :=
  (h.marked.hglue_id_left U).hasCell

/-- The two ends of the solid cylinder `[0, 1] × D²`. -/
def handleEnds : Set (I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  {q | q.1 = 0 ∨ q.1 = 1}

/-- The middle circle of the side of the solid cylinder `[0, 1] × D²`. -/
def beltSet : Set (I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  {q | (q.1 : ℝ) = 1 / 2 ∧ ‖(q.2 : EuclideanSpace ℝ (Fin 2))‖ = 1}

/-- The attaching map of a pair of planes: the end `0` goes by the first, the end `1` by the
second. -/
def footMap {X : Type*} (d : Bool → EuclideanSpace ℝ (Fin 2) → X) (q : handleEnds) : X :=
  d (decide (q.1.1 = 1)) q.1.2

variable {M₁ N₁ : ClosedOrientedManifold 1} [IsEmpty M₁.carrier] [IsEmpty N₁.carrier]
  {S₁ T₁ : BordismB M₁ N₁} {W : BordismB (toSurface S₁) (toSurface T₁)}

/-- A marked cell in the translation of a bordism of closed surfaces, read on the bordism. -/
theorem HasMarkedCell.exists_endCylinder {g : A → S₁.carrier} {C : Set T₁.carrier}
    (h : HasMarkedCell (toClass (Hom.mk W)) A g B₀ C) :
    ∃ (c : (toSurface S₁).carrier × I → W.carrier) (b : B → W.carrier),
      Handle.IsEndCylinder W c ∧ Continuous b ∧ Injective b ∧ range c ∪ range b = univ ∧
        (∀ x : A, b x = c (surfaceEquiv S₁ (g x), 1)) ∧ (∀ x, b x ∈ range c → x ∈ A) ∧
        W.outEnd '' (surfaceEquiv T₁ '' C) = b '' B₀ := by
  obtain ⟨V, c, b, hV, hc, hb, hC⟩ := h
  rw [toClass_mk] at hV
  obtain ⟨ψ, hψ, hψt⟩ := hc.exists_of_equiv (Class.mk_eq_mk_iff.1 hV)
  let e : (toTwo W).carrier ≃ₜ W.carrier := (twoCarrierEquiv W).symm.toHomeomorph
  let ι : V.carrier ≃ₜ W.carrier := ψ.trans e
  let s := (surfaceEquiv S₁).toHomeomorph
  let c' : (toSurface S₁).carrier × I → W.carrier := fun q => ι (c (s.symm q.1, q.2))
  have hr : range c' = ι '' range c := by
    rw [← range_comp]
    exact (s.symm.surjective.prodMap surjective_id).range_comp (ι ∘ c)
  refine ⟨c', ι ∘ b, ⟨?_, fun q q' h' => ?_, fun x => ?_⟩, ι.continuous.comp hb.continuous,
    ι.injective.comp hb.injective, ?_, fun x => ?_, fun x hx => ?_, ?_⟩
  · exact ι.continuous.comp
      (hc.continuous.comp ((s.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hc.injective (ι.injective h'))
    exact Prod.ext (s.symm.injective h₁) h₂
  · refine (congrArg e (hψ.apply_zero _)).trans ?_
    show (twoCarrierEquiv W).symm (twoCarrierEquiv W
      (W.inCollar (collarEquiv S₁ (halfLineMk 0, s.symm x)))) = W.inEnd x
    rw [Diffeomorph.symm_apply_apply]
    exact congrArg (fun z => W.inCollar (halfLineMk 0, z)) (s.apply_symm_apply x)
  · rw [hr, range_comp, ← image_union, hb.cover, image_univ, ι.surjective.range_eq]
  · exact (congrArg ι (hb.attach x)).trans
      (congrArg (fun z => ι (c (z, 1))) (s.symm_apply_apply (g x)).symm)
  · exact hb.mem x (ι.injective.mem_set_image.1 (hr ▸ hx))
  · rw [image_comp, hC, image_image, image_image]
    refine image_congr fun p _ => Eq.symm ((congrArg e (hψt p)).trans ?_)
    show (twoCarrierEquiv W).symm (twoCarrierEquiv W
      (W.outCollar (collarEquiv T₁ (halfLineMk 0, p)))) = W.outEnd (surfaceEquiv T₁ p)
    rw [Diffeomorph.symm_apply_apply]
    rfl

/-- **A bordism of surfaces whose translation is a slab with a free ball is a handle of index
zero.** -/
theorem isZeroHandle_of_hasCell {g : (∅ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
      S₁.carrier} (h : HasCell (toClass (Hom.mk W)) ∅ g) : Handle.IsZeroHandle W := by
  obtain ⟨c, b, hc, hb, hbi, hu, -, hm, -⟩ := h.marked.exists_endCylinder
  refine ⟨c, b, hc, hb, hbi, Set.disjoint_left.2 ?_, codisjoint_iff.2 hu⟩
  rintro x hx ⟨z, rfl⟩
  exact hm z hx

/-- **A bordism of surfaces whose translation is a slab with a solid cylinder attached along two
planes is a handle of index one with these feet.** -/
theorem isOneHandle_of_hasCell {d : Bool → EuclideanSpace ℝ (Fin 2) → S₁.carrier}
    (h : HasCell (toClass (Hom.mk W)) handleEnds (footMap d))
    (hd : Handle.IsDiscPair fun i => surfaceEquiv S₁ ∘ d i) :
    Handle.IsOneHandle W fun i => surfaceEquiv S₁ ∘ d i := by
  obtain ⟨c, b, hc, hb, hbi, hu, ha, hm, -⟩ := h.marked.exists_endCylinder
  refine ⟨hd, c, b, hc, hb, hbi, hu, fun z => ?_, fun z => ?_, hm⟩
  · refine (ha ⟨(0, z), .inl rfl⟩).trans ?_
    simp [footMap]
  · refine (ha ⟨(1, z), .inr rfl⟩).trans ?_
    simp [footMap]

/-- **A bordism of surfaces whose translation is a slab with a solid cylinder whose middle circle
is marked is a handle of index one with that belt.** -/
theorem hasBelt_of_hasMarkedCell {d : Bool → EuclideanSpace ℝ (Fin 2) → S₁.carrier}
    {C : Set T₁.carrier}
    (h : HasMarkedCell (toClass (Hom.mk W)) handleEnds (footMap d) beltSet C)
    (hd : Handle.IsDiscPair fun i => surfaceEquiv S₁ ∘ d i) :
    Handle.HasBelt W (surfaceEquiv T₁ '' C) := by
  obtain ⟨c, b, hc, hb, hbi, hu, ha, hm, hC⟩ := h.exists_endCylinder
  refine ⟨_, c, b, hd, hc, hb, hbi, hu, fun z => ?_, fun z => ?_, hm, hC⟩
  · refine (ha ⟨(0, z), .inl rfl⟩).trans ?_
    simp [footMap]
  · refine (ha ⟨(1, z), .inr rfl⟩).trans ?_
    simp [footMap]

/-- A marked cell of a class with the translation of a bordism of surfaces, carried through
isomorphisms of source and target, gives the belt of that bordism. -/
theorem hasBelt_of_hasMarkedCell_conj {S T : BordismB M₁ N₁} {a : Class S T}
    {d : Bool → EuclideanSpace ℝ (Fin 2) → S.carrier} {C : Set T.carrier}
    (h : HasMarkedCell a handleEnds (footMap d) beltSet C)
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ (d i)) (hdi : Injective (uncurry d))
    (p : CollarDiffeo S₁ S) (q : CollarDiffeo T T₁)
    (hW : toClass (Hom.mk W) =
      Class.vcomp (Class.ofDiffeo p) (Class.vcomp a (Class.ofDiffeo q))) :
    Handle.HasBelt W (surfaceEquiv T₁ '' ((fun v => q v) '' C)) :=
  hasBelt_of_hasMarkedCell (d := fun i z => p.symm (d i z))
    (hW ▸ (h.vcomp_ofDiffeo q).ofDiffeo_vcomp p)
    ⟨fun i => (Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff (surfaceEquiv S₁)).2
      ((Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff p.symm.toDiffeomorph).2 (hd i)),
    fun _ _ e => hdi (p.symm.toDiffeomorph.injective ((surfaceEquiv S₁).injective e))⟩

end BordismPresentation.Generation
