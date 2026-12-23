/-
Fields glued from pieces along a given map.
-/
import Canon.BlobComplex.Fields
import Canon.Lemmas.ChainFactorization.BlobImages

/-!
# Fields glued from pieces along a map

A field `x` on `X` is assembled from a field `a` on `P` along a map `f : P → X` if some gluing
decomposition with composite `f` glues `a` to `x`.  By strict associativity `x` depends on `f`
and `a` only.  Assembling composes, is natural in homeomorphisms and respects disjoint unions.

## Main definitions

* `BlobComplex.SystemOfFields.Assembles S f a x`: the field `x` is glued from `a` along `f`.
* `BlobComplex.GluingSequence.sumRight`: a gluing decomposition next to a fixed manifold.
-/

open Set Topology

noncomputable section

namespace BlobComplex

variable {k : ℕ}

/-- The gluing `g` next to a manifold `Z` that is left alone. -/
def Gluing.sumRight {X W : Manifold (k + 1)} (g : Gluing X W) (Z : Manifold (k + 1)) :
    Gluing (X.sum Z) (W.sum Z) where
  seam := g.seam
  fst := ⟨fun p => ⟨Sum.inl (g.fst p).1, (Manifold.inl_mem_boundarySet _).2 (g.fst p).2⟩,
    Continuous.subtype_mk
      (continuous_inl.comp (continuous_subtype_val.comp g.fst.continuous)) _⟩
  snd := ⟨fun p => ⟨Sum.inl (g.snd p).1, (Manifold.inl_mem_boundarySet _).2 (g.snd p).2⟩,
    Continuous.subtype_mk
      (continuous_inl.comp (continuous_subtype_val.comp g.snd.continuous)) _⟩
  fst_injective _ _ h := g.fst_injective (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
  snd_injective _ _ h := g.snd_injective (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
  disjoint_range := disjoint_left.2 fun _ hx hy => by
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact disjoint_left.1 g.disjoint_range ⟨p, rfl⟩
      ⟨q, Subtype.ext (Sum.inl.inj (congrArg Subtype.val hq))⟩
  proj := ⟨Sum.map g.proj id, g.proj.continuous.sumMap continuous_id⟩
  proj_surjective w := by
    rcases w with w | z
    · obtain ⟨x, rfl⟩ := g.proj_surjective w
      exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr z, rfl⟩
  proj_eq_iff x y := by
    constructor
    · intro h
      rcases x with x | x <;> rcases y with y | y
      · rcases (g.proj_eq_iff x y).1 (Sum.inl.inj h) with rfl | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        exacts [Or.inl rfl, Or.inr ⟨p, Or.inl ⟨rfl, rfl⟩⟩, Or.inr ⟨p, Or.inr ⟨rfl, rfl⟩⟩]
      · exact (Sum.inl_ne_inr h).elim
      · exact (Sum.inr_ne_inl h).elim
      · exact Or.inl (congrArg Sum.inr (Sum.inr.inj h))
    · rintro (rfl | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · rfl
      · exact congrArg Sum.inl ((g.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inl ⟨rfl, rfl⟩⟩))
      · exact congrArg Sum.inl ((g.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inr ⟨rfl, rfl⟩⟩))

/-- A gluing decomposition next to a manifold `Z` that is left alone. -/
def GluingSequence.sumRight :
    ∀ {k : ℕ} {X W : Manifold k}, GluingSequence X W → ∀ Z : Manifold k,
      GluingSequence (X.sum Z) (W.sum Z)
  | _, X, W, .homeo e, Z => .homeo (e.sumCongr (Homeomorph.refl Z) : X.sum Z ≃ₜ W.sum Z)
  | _, _, _, .glue g h, Z => .glue (g.sumRight Z) (h.sumRight Z)

theorem GluingSequence.sumRight_proj :
    ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W) (Z : Manifold k) (p : X.sum Z),
      (h.sumRight Z).proj p = Sum.map h.proj id p
  | _, _, _, .homeo e, Z, p => by cases p <;> rfl
  | _, _, _, .glue g h, Z, p =>
    ((h.sumRight Z).proj.comp_apply (g.sumRight Z).proj p).trans
      ((h.sumRight_proj Z _).trans (by cases p <;> rfl))

namespace Manifold

/-- A continuous bijection of compact manifolds is a homeomorphism. -/
def homeoOfBijective {X W : Manifold k} (f : X → W) (hf : Continuous f)
    (hb : Function.Bijective f) : X ≃ₜ W :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf

@[simp] theorem homeoOfBijective_apply {X W : Manifold k} (f : X → W) (hf : Continuous f)
    (hb : Function.Bijective f) (x : X) : homeoOfBijective f hf hb x = f x :=
  rfl

/-- The empty manifold. -/
def none (k : ℕ) : Manifold k where
  carrier := PEmpty.{1}
  isTopologicalManifold := ⟨inferInstance, inferInstance, fun x => x.elim⟩

instance (k : ℕ) : IsEmpty (none k) := inferInstanceAs (IsEmpty PEmpty.{1})

/-- Adding the empty manifold changes nothing. -/
def sumNone (X : Manifold k) : X.sum (none k) ≃ₜ X :=
  homeoOfBijective (Sum.elim id fun x => x.elim)
    (continuous_sumElim.2 ⟨continuous_id, continuous_of_discreteTopology⟩)
    ⟨fun x y h => by
      rcases x with x | x
      · rcases y with y | y
        · exact congrArg Sum.inl h
        · exact y.elim
      · exact x.elim, fun x => ⟨Sum.inl x, rfl⟩⟩

end Manifold

/-- The empty seam on the manifold `Z`: nothing is glued. -/
def Gluing.trivial (Z : Manifold (k + 1)) : Gluing Z Z where
  seam := Manifold.none k
  fst := ⟨fun x => x.elim, continuous_of_discreteTopology⟩
  snd := ⟨fun x => x.elim, continuous_of_discreteTopology⟩
  fst_injective x := x.elim
  snd_injective x := x.elim
  disjoint_range := disjoint_left.2 fun _ ⟨x, _⟩ => x.elim
  proj := ⟨id, continuous_id⟩
  proj_surjective := Function.surjective_id
  proj_eq_iff _ _ := ⟨Or.inl, fun h => h.elim id fun ⟨p, _⟩ => p.elim⟩

namespace SystemOfFields

variable {n : ℕ} (S : SystemOfFields n)

theorem map_symm {X Y : Manifold k} (e : X ≃ₜ Y) (x : S.Field Y) :
    S.map e (S.map e.symm x) = x := by
  rw [← S.map_trans, e.symm_trans_self, S.map_refl]

theorem map_symm' {X Y : Manifold k} (e : X ≃ₜ Y) (x : S.Field X) :
    S.map e.symm (S.map e x) = x := by
  rw [← S.map_trans, e.self_trans_symm, S.map_refl]

/-- A field on the empty manifold is a unit for disjoint union. -/
theorem map_sumNone (X : Manifold k) (x : S.Field X) (r : S.Field (Manifold.none k))
    (hr : ∀ r', r' = r) :
    S.map (Manifold.sumNone X) (S.sumEquiv _ _ (x, r)) = x := by
  let e₁ : (X.sum (Manifold.none k)).sum (Manifold.none k) ≃ₜ X.sum (Manifold.none k) :=
    (Manifold.sumNone X).sumCongr (Homeomorph.refl _)
  let e₂ : (X.sum (Manifold.none k)).sum (Manifold.none k) ≃ₜ X.sum (Manifold.none k) :=
    (Homeomorph.sumAssoc X (Manifold.none k) (Manifold.none k) :
      (X.sum (Manifold.none k)).sum (Manifold.none k) ≃ₜ
        X.sum ((Manifold.none k).sum (Manifold.none k))).trans
      ((Homeomorph.refl X).sumCongr (Manifold.sumNone (Manifold.none k)))
  have he : e₁ = e₂ := Homeomorph.ext fun p => by
    rcases p with (p | p) | p
    exacts [rfl, p.elim, p.elim]
  have h₁ : S.map e₁ (S.sumEquiv _ _ (S.sumEquiv X _ (x, r), r)) =
      S.sumEquiv _ _ (S.map (Manifold.sumNone X) (S.sumEquiv _ _ (x, r)), r) :=
    (S.map_sumEquiv _ _ _ _).trans (by rw [S.map_refl])
  have h₂ : S.map e₂ (S.sumEquiv _ _ (S.sumEquiv X _ (x, r), r)) = S.sumEquiv _ _ (x, r) :=
    (S.map_trans _ _ _).trans ((congrArg (S.map _) (S.map_sumAssoc X _ _ x r r)).trans
      ((S.map_sumEquiv _ _ _ _).trans (by rw [S.map_refl, hr (S.map _ _)])))
  rw [he, h₂] at h₁
  exact (Prod.ext_iff.1 ((S.sumEquiv _ _).injective h₁)).1.symm

/-- Nothing is glued along the empty seam: the field stays. -/
theorem glue_trivial {Z : Manifold (k + 1)} (z : S.Field Z) :
    S.glue (Gluing.trivial Z) z = some z := by
  have hk : k ≤ n := by
    by_contra h
    exact (S.isEmpty_field Z (by omega)).false z
  obtain ⟨r⟩ := S.nonempty_unique_field (Manifold.none k) hk inferInstance
  let N := Manifold.none k
  let j : (N.sum N).sum Z.boundary ≃ₜ Z.boundary :=
    (Homeomorph.sumComm (N.sum N) Z.boundary :
      (N.sum N).sum Z.boundary ≃ₜ Z.boundary.sum (N.sum N)).trans
        (((Homeomorph.refl Z.boundary).sumCongr (Manifold.sumNone N) :
          Z.boundary.sum (N.sum N) ≃ₜ Z.boundary.sum N).trans (Manifold.sumNone Z.boundary))
  have hs : (S.glue (Gluing.trivial Z) z).isSome := by
    refine S.isSome_glue (Gluing.trivial Z) Z.boundary (.homeo j) ?_ z r.default (S.bd z)
      (congrArg some ?_)
    · rintro (p | p) <;> exact p.elim
    · refine (S.map_trans _ _ _).trans ((congrArg (S.map _) (S.map_sumComm _ _ _ _)).trans ?_)
      refine (S.map_trans _ _ _).trans ((congrArg (S.map _) (S.map_sumEquiv _ _ _ _)).trans ?_)
      have h₁ : S.map (Manifold.sumNone N) (S.sumEquiv N N (r.default, r.default)) = r.default :=
        r.uniq _
      refine (congrArg (fun q => S.map (Manifold.sumNone Z.boundary) (S.sumEquiv _ _ q))
        (Prod.ext (y := (S.bd z, r.default)) (S.map_refl _ _) h₁)).trans ?_
      exact S.map_sumNone _ _ _ r.uniq
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
  have := S.glue_assoc (.glue (Gluing.trivial Z) (.homeo (Homeomorph.refl Z)))
    (.homeo (Homeomorph.refl Z)) (ContinuousMap.ext fun _ => rfl) z w z
    ((congrArg (fun o => Option.bind o _) hw).trans (congrArg some (S.map_refl _ w)))
    (S.glueAlong_refl z)
  rw [hw, this]

/-- Gluing next to a manifold that is left alone keeps the field on it. -/
theorem glueAlong_sumRight :
    ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W) (Z : Manifold k) (x : S.Field X)
      (z : S.Field Z), S.glueAlong (h.sumRight Z) (S.sumEquiv X Z (x, z)) =
        (S.glueAlong h x).map fun w => S.sumEquiv W Z (w, z)
  | _, _, _, .homeo e, Z, x, z =>
    congrArg some ((S.map_sumEquiv e (Homeomorph.refl Z) x z).trans (by rw [S.map_refl]))
  | _, _, _, .glue g h, Z, x, z => by
    show (S.glue (g.sumRight Z) _).bind _ = ((S.glue g x).bind _).map _
    rw [S.glue_sumEquiv g (Gluing.trivial Z) (g.sumRight Z) (fun _ => rfl) (fun _ => rfl) x z,
      S.glue_trivial]
    cases S.glue g x with
    | none => rfl
    | some w => exact glueAlong_sumRight h Z w z

/-- The field `x` on `X` is glued from the field `a` on `P` along a gluing decomposition with
composite map `f`. -/
def Assembles {P X : Manifold k} (f : P → X) (a : S.Field P) (x : S.Field X) : Prop :=
  ∃ h : GluingSequence P X, (∀ p, h.proj p = f p) ∧ S.glueAlong h a = some x

namespace Assembles

variable {S} {P Q X Z : Manifold k}

/-- A field assembled along a map is unique. -/
theorem unique {f : P → X} {a : S.Field P} {x x' : S.Field X} (H : S.Assembles f a x)
    (H' : S.Assembles f a x') : x = x' := by
  obtain ⟨h, hf, hx⟩ := H
  obtain ⟨h', hf', hx'⟩ := H'
  exact S.glue_assoc h h' (ContinuousMap.ext fun p => (hf p).trans (hf' p).symm) a x x' hx hx'

/-- Assembling along equal maps. -/
theorem congr_map {f f' : P → X} {a : S.Field P} {x : S.Field X} (H : S.Assembles f a x)
    (hf : ∀ p, f p = f' p) : S.Assembles f' a x :=
  H.imp fun _ h => ⟨fun p => (h.1 p).trans (hf p), h.2⟩

/-- A homeomorphism assembles the transported field. -/
theorem homeo (e : P ≃ₜ X) (a : S.Field P) : S.Assembles e a (S.map e a) :=
  ⟨.homeo e, fun _ => rfl, rfl⟩

/-- Assembling composes. -/
theorem comp {f : P → Z} {g : Z → X} {a : S.Field P} {z : S.Field Z} {x : S.Field X}
    (H : S.Assembles f a z) (H' : S.Assembles g z x) : S.Assembles (g ∘ f) a x := by
  obtain ⟨h, hf, hz⟩ := H
  obtain ⟨h', hg, hx⟩ := H'
  exact ⟨h.append h', fun p => by rw [GluingSequence.proj_append, hg, hf, Function.comp_apply],
    by rw [S.glueAlong_append, hz]; exact hx⟩

/-- Assembling after a homeomorphism. -/
theorem precomp_homeo {f : Z → X} (e : P ≃ₜ Z) {a : S.Field P} {x : S.Field X}
    (H : S.Assembles f (S.map e a) x) : S.Assembles (f ∘ e) a x :=
  (homeo e a).comp H

/-- Assembling followed by a homeomorphism. -/
theorem comp_homeo {f : P → Z} (e : Z ≃ₜ X) {a : S.Field P} {z : S.Field Z}
    (H : S.Assembles f a z) : S.Assembles (e ∘ f) a (S.map e z) :=
  H.comp (homeo e z)

/-- Assembling next to a manifold that is left alone. -/
theorem sumRight {f : P → X} {a : S.Field P} {x : S.Field X} (H : S.Assembles f a x)
    (b : S.Field Q) :
    S.Assembles (P := P.sum Q) (X := X.sum Q) (Sum.map f id) (S.sumEquiv P Q (a, b))
      (S.sumEquiv X Q (x, b)) := by
  obtain ⟨h, hf, hx⟩ := H
  refine ⟨h.sumRight Q, fun p => (h.sumRight_proj Q p).trans ?_,
    (S.glueAlong_sumRight h Q a b).trans (by rw [hx]; rfl)⟩
  cases p with
  | inl p => exact congrArg Sum.inl (hf p)
  | inr q => rfl

/-- Assembling of disjoint unions. -/
theorem sum {W : Manifold k} {f : P → X} {g : Q → W} {a : S.Field P} {x : S.Field X}
    {b : S.Field Q} {w : S.Field W} (H : S.Assembles f a x) (H' : S.Assembles g b w) :
    S.Assembles (P := P.sum Q) (X := X.sum W) (Sum.map f g) (S.sumEquiv P Q (a, b))
      (S.sumEquiv X W (x, w)) := by
  have h1 := H.sumRight b
  have h2 := (H'.sumRight x).comp_homeo (X := X.sum W)
    (Homeomorph.sumComm W X : W.sum X ≃ₜ X.sum W)
  rw [S.map_sumComm] at h2
  rw [← S.map_sumComm X Q x b] at h2
  have h3 := precomp_homeo (P := X.sum Q) (Z := Q.sum X)
    (Homeomorph.sumComm X Q : X.sum Q ≃ₜ Q.sum X) h2
  refine (h1.comp h3).congr_map fun p => ?_
  cases p <;> rfl

end Assembles

end SystemOfFields

end BlobComplex

end
