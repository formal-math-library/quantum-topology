import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveRestriction
import Canon.Lemmas.DerivedGeometry.Sieves.DisjointUnion
import Canon.Lemmas.InfinityCat.LocalAlongExistence

/-!
# A finite discrete diagram among the arrows it generates

Let a discrete simplicial set with finitely many vertices map to `L` over `B`, each vertex
strongly initial among the objects receiving a map from it, and let the objects receiving maps
from two different ones lie where a left fibration over `B` has contractible fibres.  Then that
left fibration is local along the map to the objects receiving a map from one of them.

## Main results

* `InfinityCat.LeftLocalization.isLocalAlong_receiving`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {B L D : SSet.{u}} {M : Over B} (p : L ⟶ B) (f : D ⟶ L)

/-- A simplicial set is discrete when all its simplices are degenerate on their vertices. -/
abbrev IsDiscrete (D : SSet.{u}) : Prop :=
  ∀ (m : SimplexCategory) (z : D.obj (op m)), ∃ x : D _⦋0⦌,
    z = D.map (SimplexCategory.const m ⦋0⦌ 0).op x

/-- The objects that receive a map from `x`. -/
abbrev receiving (x : L _⦋0⦌) : Set (L _⦋0⦌) :=
  {z | Nonempty (SSet.Edge x z)}

omit f in
/-- A constant simplex of a simplicial subset comes from its vertex. -/
theorem map_const_mem (A : D.Subcomplex) {m : SimplexCategory} {x : D _⦋0⦌}
    (hx : x ∈ A.obj (op ⦋0⦌)) :
    D.map (SimplexCategory.const m ⦋0⦌ 0).op x ∈ A.obj (op m) :=
  A.map _ hx

omit p in
/-- The range of a map out of a discrete simplicial set is the union of its points. -/
theorem range_eq_iSup_points (hD : IsDiscrete D) :
    SSet.Subcomplex.range f =
      ⨆ x : D _⦋0⦌, SSet.Subcomplex.range (SSet.const (f.app _ x) : (Δ[0] : SSet.{u}) ⟶ L) := by
  ext m z
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj, Set.mem_range]
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨x, rfl⟩ := hD m.unop d
    exact ⟨x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0), by
      rw [SSet.const_app]
      exact (NatTrans.naturality_apply f _ x).symm⟩
  · rintro ⟨x, t, rfl⟩
    exact ⟨D.map (SimplexCategory.const m.unop ⦋0⦌ 0).op x, by
      rw [SSet.const_app]
      exact NatTrans.naturality_apply f _ x⟩

/-- **Points descend to the objects they generate.** -/
theorem isLocalAlong_receiving (hM : SSet.leftFibrations M.hom) (hD : IsDiscrete D)
    [Finite (D _⦋0⦌)] (Z : Set (L _⦋0⦌))
    (hinit : ∀ x, IsStronglyInitial
      (X := (fullSubcomplex L (receiving (f.app _ x)) : SSet.{u}))
      ⟨f.app _ x, (vertex_mem_fullSubcomplex_iff _).2 ⟨SSet.Edge.id _⟩⟩)
    (hPZ : ∀ x y, x ≠ y → receiving (f.app _ x) ∩ receiving (f.app _ y) ⊆ Z)
    (hZ : ∀ z ∈ Z, ∀ (n : ℕ) (u : (∂Δ[n] : SSet.{u}) ⟶ M.left),
      u ≫ M.hom = SSet.const (p.app _ z) →
        ∃ w : Δ[n] ⟶ M.left, ∂Δ[n].ι ≫ w = u ∧ w ≫ M.hom = SSet.const (p.app _ z))
    (f' : D ⟶ ((⨆ x, fullSubcomplex L (receiving (f.app _ x))) : L.Subcomplex))
    (hf : f' ≫ SSet.Subcomplex.ι _ = f) :
    SSet.IsLocalAlong (Over.homMk f' (by dsimp; rw [reassoc_of% hf]) :
      Over.mk (f ≫ p) ⟶
        Over.mk ((⨆ x, fullSubcomplex L (receiving (f.app _ x)) : L.Subcomplex).ι ≫ p)) M := by
  classical
  let R : L.Subcomplex := ⨆ x, fullSubcomplex L (receiving (f.app _ x))
  -- one vertex over each value
  let T : Set (D _⦋0⦌) := Set.range (Set.rangeSplitting fun x => f.app _ x)
  have hrep : ∀ y, ∃ x ∈ T, f.app _ x = f.app _ y := fun y =>
    ⟨_, ⟨⟨_, y, rfl⟩, rfl⟩, Set.apply_rangeSplitting (fun x => f.app _ x) _⟩
  have hinj : ∀ x ∈ T, ∀ y ∈ T, f.app _ x = f.app _ y → x = y := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    exact congrArg _ (Subtype.ext ((Set.apply_rangeSplitting (fun x => f.app _ x) a).symm.trans
      (h.trans (Set.apply_rangeSplitting (fun x => f.app _ x) b))))
  let X : D.Subcomplex := fullSubcomplex D T
  -- the others lie over `Z`
  let N : D.Subcomplex := fullSubcomplex D {y | f.app _ y ∈ Z}
  have hX : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (sieveRes (f ≫ p) M.hom (le_top : X ≤ ⊤)) := by
    have hsup : N ⊔ X = ⊤ := by
      refine top_le_iff.1 fun m z _ => ?_
      obtain ⟨x, rfl⟩ := hD m.unop z
      by_cases hx : x ∈ T
      · exact Or.inr (map_const_mem X ((vertex_mem_fullSubcomplex_iff _).2 hx))
      · obtain ⟨y, hy, hxy⟩ := hrep x
        refine Or.inl (map_const_mem N ((vertex_mem_fullSubcomplex_iff _).2
          (hPZ x y (fun e => hx (e ▸ hy)) ⟨⟨SSet.Edge.id _⟩, ?_⟩)))
        show Nonempty (SSet.Edge (f.app _ y) (f.app _ x))
        rw [hxy]
        exact ⟨SSet.Edge.id _⟩
    let sq : SSet.Subcomplex.BicartSq (N ⊓ X) N X ⊤ := ⟨hsup, rfl⟩
    exact rlp_sieveRes_sup (f ≫ p) sq (rlp_sieveRes_of_fibres (f ≫ p) hM _
      (fun z hz => hZ _ hz) _ le_rfl)
  let iX : Over.mk (X.ι ≫ f ≫ p) ⟶ Over.mk (f ≫ p) := Over.homMk X.ι rfl
  have hiX : SSet.IsLocalAlong iX M := by
    let i₁ : Over.mk (X.ι ≫ f ≫ p) ⟶ Over.mk ((⊤ : D.Subcomplex).ι ≫ f ≫ p) :=
      Over.homMk (SSet.Subcomplex.homOfLE le_top) (homOfLE_comp (f ≫ p) le_top)
    let i₂ : Over.mk ((⊤ : D.Subcomplex).ι ≫ f ≫ p) ⟶ Over.mk (f ≫ p) :=
      Over.homMk (⊤ : D.Subcomplex).ι rfl
    have h₂ : SSet.IsLocalAlong i₂ M := SSet.isLocalAlong_of_leftAnodyne i₂
      (fun _ _ q hq => HasLiftingProperty.of_left_iso (⊤ : D.Subcomplex).ι q) hM
    have h₁ : SSet.IsLocalAlong i₁ M := SSet.isLocalAlong_of_restricts hM hX
    have e : i₁ ≫ i₂ = iX := Over.OverMorphism.ext rfl
    exact e ▸ h₁.comp h₂
  -- the chosen points
  let g : (X : SSet.{u}) ⟶ L := X.ι ≫ f
  have hXD : IsDiscrete (X : SSet.{u}) := fun m z => by
    obtain ⟨x, hx⟩ := hD m z.1
    refine ⟨⟨x, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, Subtype.ext hx⟩
    have h₁ := (vertex_mem_fullSubcomplex_iff _).1
      (X.map (SimplexCategory.const ⦋0⦌ m 0).op z.2)
    rw [hx, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.const ⦋0⦌ m 0 ≫ SimplexCategory.const m ⦋0⦌ 0 = 𝟙 _ from
        SimplexCategory.isTerminalZero.hom_ext _ _, op_id, D.map_id] at h₁
    exact h₁
  have : Mono g := by
    have : ∀ m, Mono (g.app m) := fun m => by
      rw [CategoryTheory.mono_iff_injective]
      intro z z' h
      obtain ⟨x, rfl⟩ := hXD m.unop z
      obtain ⟨x', rfl⟩ := hXD m.unop z'
      have h' := congrArg (L.map (SimplexCategory.const ⦋0⦌ m.unop 0).op) h
      simp only [← NatTrans.naturality_apply g, ← Functor.map_comp_apply, ← op_comp,
        show SimplexCategory.const ⦋0⦌ m.unop 0 ≫ SimplexCategory.const m.unop ⦋0⦌ 0 = 𝟙 _ from
          SimplexCategory.isTerminalZero.hom_ext _ _, op_id, Functor.map_id_apply] at h'
      have := hinj x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2) x'.1
        ((vertex_mem_fullSubcomplex_iff _).1 x'.2) h'
      rw [Subtype.ext this]
    exact NatTrans.mono_of_mono_app g
  let K : L.Subcomplex := SSet.Subcomplex.range g
  have hR : R = ⨆ x : (X : SSet.{u}) _⦋0⦌, fullSubcomplex L (receiving (g.app _ x)) := by
    refine le_antisymm (iSup_le fun y => ?_) (iSup_le fun x => le_iSup
      (fun y => fullSubcomplex L (receiving (f.app _ y))) x.1)
    obtain ⟨x, hx, hxy⟩ := hrep y
    rw [← hxy]
    exact le_iSup (fun x => fullSubcomplex L (receiving (g.app _ x)))
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
  have hKR : K ≤ R := by
    rintro m _ ⟨z, rfl⟩
    rw [show g.app m z = f.app m z.1 from rfl, ← hf]
    exact (f'.app m z.1).2
  have hK : (MorphismProperty.monomorphisms SSet.{u}).rlp (sieveRes p M.hom hKR) := by
    have : Finite ((X : SSet.{u}) _⦋0⦌) := Finite.of_injective Subtype.val Subtype.val_injective
    have hle : (⨆ x : (X : SSet.{u}) _⦋0⦌,
        SSet.Subcomplex.range (SSet.const (g.app _ x) : (Δ[0] : SSet.{u}) ⟶ L)) ≤
          ⨆ x : (X : SSet.{u}) _⦋0⦌, fullSubcomplex L (receiving (g.app _ x)) := by
      rw [← range_eq_iSup_points g hXD, ← hR]
      exact hKR
    have h := rlp_sieveRes_points p hM (fun x => g.app _ x) (fun x => receiving (g.app _ x)) Z
      (fun x y hxy => hPZ x.1 y.1 fun e => hxy (Subtype.ext e))
      (fun _ => ⟨SSet.Edge.id _⟩) (fun x => hinit x.1) hZ hle
    suffices ∀ (A A' : L.Subcomplex) (hA : A ≤ A'),
        A = (⨆ x : (X : SSet.{u}) _⦋0⦌,
          SSet.Subcomplex.range (SSet.const (g.app _ x) : (Δ[0] : SSet.{u}) ⟶ L)) →
        A' = (⨆ x : (X : SSet.{u}) _⦋0⦌, fullSubcomplex L (receiving (g.app _ x))) →
        (MorphismProperty.monomorphisms SSet.{u}).rlp (sieveRes p M.hom hA) from
      this K R hKR (range_eq_iSup_points g hXD) hR
    rintro _ _ hA rfl rfl
    exact h
  let gX : Over.mk (X.ι ≫ f ≫ p) ⟶ Over.mk (R.ι ≫ p) :=
    iX ≫ Over.homMk f' (by dsimp; rw [reassoc_of% hf])
  refine SSet.IsLocalAlong.of_comp_left hiX (?_ : SSet.IsLocalAlong gX M)
  let j₁ : Over.mk (X.ι ≫ f ≫ p) ⟶ Over.mk (K.ι ≫ p) :=
    Over.homMk (SSet.Subcomplex.toRange g) (by
      dsimp
      rw [← Category.assoc, SSet.Subcomplex.toRange_ι]
      rfl)
  let j₂ : Over.mk (K.ι ≫ p) ⟶ Over.mk (R.ι ≫ p) :=
    Over.homMk (SSet.Subcomplex.homOfLE hKR) (homOfLE_comp p hKR)
  have e : j₁ ≫ j₂ = gX := by
    refine Over.OverMorphism.ext ((cancel_mono R.ι).1 ?_)
    show (SSet.Subcomplex.toRange g ≫ SSet.Subcomplex.homOfLE hKR) ≫ R.ι = (X.ι ≫ f') ≫ R.ι
    rw [Category.assoc, Category.assoc, SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.toRange_ι, hf]
  have hj₁ : SSet.IsLocalAlong j₁ M := SSet.isLocalAlong_of_leftAnodyne j₁
    (fun _ _ q hq => HasLiftingProperty.of_left_iso (SSet.Subcomplex.toRange g) q) hM
  exact e ▸ hj₁.comp (SSet.isLocalAlong_of_restricts hM hK)

end InfinityCat.LeftLocalization

end
