import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.SchematicMap
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteLoci

/-!
# Pairs of points of a separated prestack

Where two points over one algebra agree is cut out by an ideal when the diagonal is a closed
immersion: common targets of edges with one map kill it, and every map killing it has one.

## Main results

* `DerivedGeometry.DiscretePoint.exists_ideal_of_diagonal`: the ideal of a pair.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map killing the kernel of a surjection factors through it. -/
private theorem exists_comp_eq_of_ker_le {A B K : CommAlgCat.{u} k} (ν : A ⟶ B)
    (hν : Function.Surjective ν.hom) (ξ : A ⟶ K) (h : RingHom.ker ν.hom ≤ RingHom.ker ξ.hom) :
    ∃ φ : B ⟶ K, ν ≫ φ = ξ := by
  let Q := Ideal.quotientKerAlgEquivOfSurjective hν
  refine ⟨CommAlgCat.ofHom ((Ideal.Quotient.liftₐ _ ξ.hom h).comp Q.symm.toAlgHom),
    CommAlgCat.hom_ext (AlgHom.ext fun a ↦ ?_)⟩
  show Ideal.Quotient.liftₐ _ ξ.hom h (Q.symm (ν.hom a)) = ξ.hom a
  rw [show Q.symm (ν.hom a) = Ideal.Quotient.mk _ a from Q.injective (by simp [Q])]
  rfl

/-- The kernel of a composite contains that of its first map. -/
private theorem apply_eq_zero_of_comp {A B C : CommAlgCat.{u} k} {f : A ⟶ B} {g : B ⟶ C}
    {h : A ⟶ C} (e : f ≫ g = h) {a : A} (ha : f.hom a = 0) : h.hom a = 0 := by
  subst e
  exact (congrArg g.hom ha).trans (map_zero _)

/-- A composite with a surjection on its right and an isomorphism on its left is surjective. -/
private theorem surjective_iso_comp {A B C : CommAlgCat.{u} k} (a : A ≅ B) (m : B ⟶ C)
    (hm : Function.Surjective m.hom) : Function.Surjective (a.hom ≫ m).hom :=
  hm.comp (ConcreteCategory.bijective_of_isIso a.hom).2

/-- The kernel of a composite with an isomorphism on its left. -/
private theorem apply_eq_zero_iff {A B : CommAlgCat.{u} k} {a b : A ⟶ B} (e : a = b) {x : A} :
    a.hom x = 0 ↔ b.hom x = 0 := by
  subst e
  rfl

/-- Elements killed on the way to a point are killed there. -/
private theorem pointMap_eq_zero_of_compStruct {P : SSet.{u + 1}} (q : P ⟶ animatedAlgebras k)
    {y w z z' : P _⦋0⦌} {a : SSet.Edge y w} {b : SSet.Edge w z} {c : SSet.Edge y z}
    {e : SSet.Edge y z'} (t : SSet.Edge.CompStruct a b c) (hz : z = z') (he : c.edge = e.edge)
    {r : pointRing (animatedAlgebras.piZero k) q y}
    (h : (pointMap (animatedAlgebras.piZero k) q a).hom r = 0) :
    (pointMap (animatedAlgebras.piZero k) q e).hom r = 0 := by
  subst hz
  obtain rfl : c = e := SSet.Edge.ext he
  exact apply_eq_zero_of_comp (nerve.homEquiv_comp (t.map (q ≫ animatedAlgebras.piZero k))) h

/-- An edge surjective on `π₀` has a surjective map of rings of points. -/
private theorem surjective_pointMap {P : SSet.{u + 1}} (q : P ⟶ animatedAlgebras k) {x y : P _⦋0⦌}
    (e : SSet.Edge x y) (h : Function.Surjective (animatedAlgebras.piZeroMap (q.app _ e.edge))) :
    Function.Surjective (pointMap (animatedAlgebras.piZero k) q e).hom :=
  nerve_homEquiv_of_edge (C := CommAlgCat.{u} k)
    (P := fun {R S : CommAlgCat.{u} k} (f : R ⟶ S) ↦ Function.Surjective f.hom)
    (e.map (q ≫ animatedAlgebras.piZero k)) h

/-- Along an edge surjective on `π₀`, the algebra of a discrete point maps onto the ring of points
at its end. -/
private theorem exists_surjective {P : SSet.{u + 1}} {q : P ⟶ animatedAlgebras k}
    (Y : DiscretePoint q) {w : P _⦋0⦌} (ε : SSet.Edge Y.pt w)
    (h : Function.Surjective (animatedAlgebras.piZeroMap (q.app _ ε.edge))) :
    ∃ ν : Y.R ⟶ pointRing (animatedAlgebras.piZero k) q w,
      ν = Y.ringIso.inv ≫ pointMap (animatedAlgebras.piZero k) q ε ∧ Function.Surjective ν.hom :=
  ⟨_, rfl, surjective_iso_comp Y.ringIso.symm _ (surjective_pointMap q ε h)⟩

/-- A composite read on elements. -/
private theorem comp_apply {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g).hom a = g.hom (f.hom a) :=
  rfl

/-- An isomorphism takes zero to zero. -/
private theorem iso_apply_eq_zero {A B : CommAlgCat.{u} k} (κ : A ≅ B) {a : A} (h : a = 0) :
    κ.hom.hom a = 0 := by
  rw [h, map_zero]

/-- The map on `π₀` of the image of an edge. -/
private theorem pointMap_map {P W : SSet.{u + 1}} (q : P ⟶ animatedAlgebras k) (r : W ⟶ P)
    {x y : W _⦋0⦌} (e : SSet.Edge x y) :
    pointMap (animatedAlgebras.piZero k) q (e.map r) =
      pointMap (animatedAlgebras.piZero k) (r ≫ q) e :=
  congrArg nerve.homEquiv (SSet.Edge.ext rfl)

/-- Three maps of algebras composed in two ways. -/
private theorem comp_regroup {R A B C S : CommAlgCat.{u} k} (a : R ⟶ A) {m : A ⟶ B} {n : B ⟶ C}
    {g : A ⟶ C} (h : m ≫ n = g) (b : C ⟶ S) : a ≫ g ≫ b = (a ≫ m) ≫ n ≫ b := by
  rw [← h, Category.assoc, Category.assoc]

/-- The map of a composite with the image of an edge. -/
private theorem hom_eq_of_compStruct_map {P W : SSet.{u + 1}} {q : P ⟶ animatedAlgebras k}
    (r : W ⟶ P) {Y : DiscretePoint q} {w : W _⦋0⦌} {z : DiscretePoint (r ≫ q)}
    {ε : SSet.Edge Y.pt (r.app _ w)} {e : SSet.Edge w z.pt} {g : SSet.Edge Y.pt (r.app _ z.pt)}
    (t : SSet.Edge.CompStruct ε (e.map r) g)
    {φ : pointRing (animatedAlgebras.piZero k) (r ≫ q) w ⟶ z.R}
    (he : pointMap (animatedAlgebras.piZero k) (r ≫ q) e ≫ z.ringIso.hom = φ) :
    DiscretePoint.hom (x := Y) (y := z.map r rfl) g =
      (Y.ringIso.inv ≫ pointMap (animatedAlgebras.piZero k) q ε) ≫ φ := by
  subst he
  have h : pointMap (animatedAlgebras.piZero k) q ε ≫
      pointMap (animatedAlgebras.piZero k) q (e.map r) = pointMap (animatedAlgebras.piZero k) q g :=
    nerve.homEquiv_comp (t.map (q ≫ animatedAlgebras.piZero k))
  rw [pointMap_map] at h
  refine Eq.trans ?_ (comp_regroup Y.ringIso.inv h z.ringIso.hom)
  have hz : ∀ {a : (animatedAlgebras k) _⦋0⦌} (h₁ h₂ : a = discreteVertex z.R),
      (eqToIso (congrArg (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a) h₁) ≪≫
          discreteRingIso z.R).hom =
        (eqToIso (congrArg (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a) h₂) ≪≫
          discreteRingIso z.R).hom := fun _ _ ↦ rfl
  exact congrArg (fun m ↦ Y.ringIso.inv ≫ pointMap (animatedAlgebras.piZero k) q g ≫ m)
    (hz (z.map r rfl).over z.over)

namespace DiscretePoint

variable {W : SSet.{u + 1}} {p : W ⟶ animatedAlgebras k}

/-- **The ideal of a pair.**  When the diagonal is affine and surjective on `π₀`, two points over
one algebra agree exactly where an ideal vanishes. -/
theorem exists_ideal_of_diagonal (hp : leftFibrations p)
    (hdiag : IsAffineMorphismWith ((fibreProduct p p).ι ≫ fst _ _ ≫ p)
      {e | Function.Surjective (animatedAlgebras.piZeroMap e)} (diagonal p))
    (ω : DiscretePoint p) {τ : W _⦋0⦌} (hτ : p.app _ τ = discreteVertex ω.R) :
    ∃ I : Ideal ω.R,
      (∀ (z : DiscretePoint p) (a : SSet.Edge ω.pt z.pt) (b : SSet.Edge τ z.pt),
        hom a = hom (x := ⟨τ, ω.R, hτ⟩) b → I ≤ RingHom.ker (hom a).hom) ∧
      ∀ {K : CommAlgCat.{u} k} (ξ : ω.R ⟶ K), I ≤ RingHom.ker ξ.hom →
        ∃ (z : W _⦋0⦌) (hz : p.app _ z = discreteVertex K) (a : SSet.Edge ω.pt z)
          (b : SSet.Edge τ z), hom (y := ⟨z, K, hz⟩) a = ξ ∧
            hom (x := ⟨τ, ω.R, hτ⟩) (y := ⟨z, K, hz⟩) b = ξ := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  let F := (fibreProduct p p : SSet.{u + 1})
  let q : F ⟶ animatedAlgebras k := ((fibreProduct p p).ι ≫ fst _ _) ≫ p
  have hq : leftFibrations q := by
    have h := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct p p).flip hp
    exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ h hp
  have := quasicategory_of_leftFibrations hq
  let y : F _⦋0⦌ := ⟨(ω.pt, τ), ω.over.trans hτ.symm⟩
  let Y : DiscretePoint q := ⟨y, ω.R, ω.over⟩
  obtain ⟨c, hc, hcs⟩ := hdiag.exists_initial y
  let ε : SSet.Edge y ((diagonal p).app _ c.1.1) := (slicePointEdge c.1.2).ofEq rfl c.2.symm
  obtain ⟨ν, hν', hν⟩ := exists_surjective Y ε hcs
  refine ⟨RingHom.ker ν.hom, fun z a b hab r hr ↦ ?_, fun {K} ξ hξ ↦ ?_⟩
  · obtain ⟨a', ha', -⟩ := exists_edge_over hp a
    obtain ⟨b', hb', -⟩ := exists_edge_over hp (x := ⟨τ, ω.R, hτ⟩) b
    rw [← hab] at hb'
    let e : SSet.Edge y ((diagonal p).app _ z.pt) :=
      SSet.Edge.mk ⟨(a'.edge, b'.edge), ha'.trans hb'.symm⟩
        (Subtype.ext (Prod.ext a'.src_eq b'.src_eq)) (Subtype.ext (Prod.ext a'.tgt_eq b'.tgt_eq))
    let Z : DiscretePoint q := ⟨(diagonal p).app _ z.pt, z.R, z.over⟩
    have he : hom (x := Y) (y := Z) e = hom a := hom_eq_of_edge (x := Y) (y := Z) ha'
    obtain ⟨x, hx, hxe⟩ := exists_slicePointEdge_eq e
    let d : (pointFibreProduct (diagonal p) y : SSet.{u + 1}) _⦋0⦌ := ⟨(z.pt, x), hx.symm⟩
    obtain ⟨χ⟩ := hc.nonempty_edge d
    let χ' : SSet.Edge c.1.2 x :=
      (χ.map ((pointFibreProduct (diagonal p) y).ι ≫ snd _ _)).ofEq rfl rfl
    obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge χ'
    have hr' : (pointMap (animatedAlgebras.piZero k) q ε).hom (Y.ringIso.inv.hom r) = 0 := by
      rw [← comp_apply, ← hν']
      exact hr
    have h₀ := pointMap_eq_zero_of_compStruct q (e := slicePointEdge c.1.2)
      (SSet.Edge.CompStruct.compId ε) c.2 rfl hr'
    have h₁ := pointMap_eq_zero_of_compStruct q (e := e) t hx hxe h₀
    refine (apply_eq_zero_iff he).1 ?_
    rw [← ringIso_hom_pointMap (x := Y) (y := Z) e r]
    with_reducible exact iso_apply_eq_zero Z.ringIso h₁
  · obtain ⟨φ, hφ⟩ := exists_comp_eq_of_ker_le ν hν ξ hξ
    have hpd : leftFibrations (diagonal p ≫ q) := hp
    obtain ⟨z, hz, e, he⟩ := exists_edge_discretePoint hpd c.1.1 φ
    let Z : DiscretePoint q := ⟨(diagonal p).app _ z, K, hz⟩
    obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
      (homMk (V := (truncation 2).obj F) ε.toTruncated ≫ homMk (e.map (diagonal p)).toTruncated)
    obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff ε (e.map (diagonal p)) g).2 hg.symm
    have hgξ : hom (x := Y) (y := Z) g = ξ :=
      (hom_eq_of_compStruct_map (diagonal p) (z := ⟨z, K, hz⟩) t he).trans
        ((congrArg (· ≫ φ) hν').symm.trans hφ)
    exact ⟨z, hz, g.map ((fibreProduct p p).ι ≫ fst _ _),
      g.map ((fibreProduct p p).ι ≫ snd _ _), (hom_map (x := Y) (y := Z) g _ rfl).trans hgξ,
      (hom_map (x := Y) (y := Z) g _
        ((Category.assoc _ _ _).trans (isPullback_fibreProduct p p).w.symm |>.trans
          (Category.assoc _ _ _))).trans hgξ⟩

end DiscretePoint

end DerivedGeometry
