/-
The algebra of a collar-gluing is locally constant.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.CollarAlgebra
import Canon.Lemmas.Topology.Conical.LevelEmbedding
import Canon.Lemmas.Topology.Conical.MemberEdge

/-!
# The algebra of a collar-gluing is locally constant

For an isotopy equivalence `U ⊆ U'` of disc-like open subsets of `[-1, 1]`, the embedding of the
part of a collar-gluing over `U` in the part over `U'` has an inverse up to an isotopy along the
cylinder, an equivalence of singular manifolds.

## Main results

* `BManifold.exists_isInvertibleEdge_member_collarAlgebra`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SSet Topology InfinityCat Set
open Topology.SnglrFam (SendsPoint)
open FactorizationHomology.IntervalOp (Fam Disc)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌}
  {f : C(Points M, ℝ)}
  {T : (FactorizationHomology.IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ mfldTensor B P}
  {d : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⟶ altSliceOver (SSet.yonedaEquiv.symm M)}

/-- The family of an object of the `∞`-category of `B`-manifolds has one member. -/
theorem card_familyOf : (familyOf M.1).card = 1 :=
  (SnglrFam.isOverPt_of_mem M.2).card ⟨0⟩

/-- The embedding of the parts of a collar-gluing over an isotopy equivalence is an equivalence
of singular manifolds. -/
theorem exists_isInvertibleEdge_member_collarAlgebra (hM : IsCollarGluing M f)
    (hd : IsCollarAlgebra M f T d) {U U' : Set ℝ}
    (h : FactorizationHomology.IntervalOp.IsIsotopyEquivalence (Icc (-1 : ℝ) 1) U U')
    (hσ : SnglrFam.IsOverPt 1 (toFam.app _ ((FactorizationHomology.IntervalOp.inclEdge.{0}
      h.isDiscLike_left h.isDiscLike_right h.subset).map T).edge)) :
    ∃ (x y : snglrNerve _⦋0⦌) (e : SSet.Edge x y),
      e.edge = snglrMarkedNerve.member.app _ (SnglrFam.markAt hσ 0) ∧ IsInvertibleEdge e := by
  obtain ⟨G, hG⟩ := exists_functor_of_isByEmbeddings hd.2.2.2.2.1
  obtain ⟨L, hnat, htot, hrange⟩ := exists_legs hd hG
  have hidx := comp_indexFunctor_eq hd.2.1 hG
  let A : Disc.{0} (Icc (-1 : ℝ) 1) := ULift.up ⟨U, h.isDiscLike_left⟩
  let A' : Disc.{0} (Icc (-1 : ℝ) 1) := ULift.up ⟨U', h.isDiscLike_right⟩
  let a : A ⟶ A' := ⟨⟨h.subset⟩⟩
  obtain ⟨hf, j₀, X₀, φ, ψ, hφ, hψ, hψ', hrφ, hlevel⟩ := hM
  -- every family met has one member
  have one : ∀ W : Disc.{0} (Icc (-1 : ℝ) 1),
      (G.obj ((Disc.single (Icc (-1 : ℝ) 1)).obj W)).card = 1 := fun W =>
    congrArg ULift.down (Functor.congr_obj hidx ((Disc.single (Icc (-1 : ℝ) 1)).obj W))
  have hj₀ : ∀ l : Fin (familyOf M.1).card, l = j₀ := fun l =>
    Fin.ext (by have h1 : (familyOf M.1).card = 1 := card_familyOf; omega)
  let g : G.obj ((Disc.single (Icc (-1 : ℝ) 1)).obj A) ⟶
      G.obj ((Disc.single (Icc (-1 : ℝ) 1)).obj A') :=
    G.map ((Disc.single (Icc (-1 : ℝ) 1)).map a)
  let i : Fin (G.obj ((Disc.single (Icc (-1 : ℝ) 1)).obj A)).card := ⟨0, by rw [one A]; omega⟩
  let i' : Fin (G.obj ((Disc.single (Icc (-1 : ℝ) 1)).obj A')).card := ⟨0, by rw [one A']; omega⟩
  have hi : ∀ l, l = i := fun l => Fin.ext (by have h1 := one A; omega)
  have hi' : ∀ l, l = i' := fun l => Fin.ext (by have h1 := one A'; omega)
  obtain ⟨l, hl⟩ := htot A i
  obtain rfl := hj₀ l
  obtain ⟨l', hl'⟩ := htot A' i'
  obtain rfl : l' = l := hj₀ l'
  have hgL : g ≫ L A' = L A := hnat A A' a
  have hg : SnglrFam.HomSimplex.index g i = some i' := by
    rw [← hgL] at hl
    obtain ⟨b, hb, -⟩ := SnglrFam.exists_of_bind_eq (f := g) (g := L A') hl
    exact hb.trans (congrArg some (hi' b))
  -- the ranges are the preimages
  have range_eq : ∀ (W : Disc.{0} (Icc (-1 : ℝ) 1)) (k : Fin _) (hk : ∀ m, m = k)
      (hL : SnglrFam.HomSimplex.index (L W) k = some l'),
      range (fun x => (SnglrFam.HomSimplex.map (L W) k l' hL).1 (0, x)) =
        (fun y => f ⟨l', y⟩) ⁻¹' W.down.1 := fun W k hk hL => by
    ext y
    refine Iff.trans ?_ (hrange W ⟨l', y⟩)
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨⟨k, x⟩, hL, hx⟩
    · rintro ⟨⟨m, x⟩, hm, hx⟩
      obtain rfl := hk m
      exact ⟨x, hx⟩
  have hY : IsLevelCylinder φ (fun y => f ⟨l', y⟩) ψ :=
    { cylinder := hφ
      continuous := f.continuous.comp (continuous_sigmaMk (σ := fun m : Fin (familyOf M.1).card =>
        ((familyOf M.1).mem m).space.carrier))
      range_eq := by
        ext y
        refine Iff.trans ?_ (Set.ext_iff.1 hrφ ⟨l', y⟩)
        exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg (Sigma.mk l') hz⟩,
          fun ⟨z, hz⟩ => ⟨z, eq_of_heq (Sigma.mk.inj hz).2⟩⟩
      level := hlevel
      contDiff := hψ
      deriv_pos := hψ' }
  have const : ∀ {X Y : SnglrFam} {m : Fin X.card} {n : Fin Y.card} (q : X ⟶ Y)
      (hq : SnglrFam.HomSimplex.index q m = some n),
      IsOpenEmbeddingFamily (Fin 0 → ℝ)
        fun z : (Fin 0 → ℝ) × _ => (SnglrFam.HomSimplex.map q m n hq).1 (0, z.2) :=
    fun q hq => (SnglrFam.HomSimplex.map q _ _ hq).2.pullback (A := fun _ => 0) contDiff_const
  obtain ⟨k, H, H', hk, hH, hH', h₀, h₁, h₀', h₁'⟩ := hY.exists_isotopyInverse
    (fun y => hf ⟨l', y⟩) h (g := fun x => (SnglrFam.HomSimplex.map g i i' hg).1 (0, x))
    (const (L A) hl) (const (L A') hl') (fun x => by
      obtain ⟨hg', hx⟩ := (show SendsPoint (L A) ⟨i, x⟩
        ⟨l', (SnglrFam.HomSimplex.map (L A') i' l' hl').1
          (0, (SnglrFam.HomSimplex.map g i i' hg).1 (0, x))⟩ from
        hgL ▸ (SnglrFam.sendsPoint_comp_iff g (L A') _ _).2
          ⟨⟨i', (SnglrFam.HomSimplex.map g i i' hg).1 (0, x)⟩, ⟨hg, rfl⟩, ⟨hl', rfl⟩⟩)
      exact hx.symm)
    (range_eq A i hi hl) (range_eq A' i' hi' hl')
  obtain ⟨e, he, hinv⟩ := exists_isInvertibleEdge_of_isotopies
    (X := (G.obj ((Disc.single (Icc (-1 : ℝ) 1)).obj A)).mem i)
    (SnglrFam.HomSimplex.map g i i' hg) ⟨fun z => k z.2, hk⟩ hH hH' h₀ h₁ h₀' h₁'
  have hbase : toFam.app _ ((FactorizationHomology.IntervalOp.inclEdge.{0} h.isDiscLike_left
      h.isDiscLike_right h.subset).map T).edge =
        (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
    (congrArg (fun τ : (FactorizationHomology.IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶
      snglrTensorNerve => τ.app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((Disc.single (Icc (-1 : ℝ) 1)).map a))) hG).trans
      (congrArg ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌))
        (nerveMap_app_mk₁ G ((Disc.single (Icc (-1 : ℝ) 1)).map a)))
  refine ⟨_, _, e, ?_, hinv⟩
  rw [SnglrFam.markAt_congr hbase hσ (hbase ▸ hσ),
    SnglrFam.member_markAt_ofNerve g _ hi hi' hg]
  exact he

end BManifold

end
