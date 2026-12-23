/-
Making natural equivalences on a simplicial subset into equalities.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.LiftsOverNerve

/-!
# Extending natural equivalences over the nerve of a category

A natural equivalence over the nerve of a category, on a simplicial subset of the source, from
the restriction of a map into a quasicategory extends to a natural equivalence over the nerve
from the map.  So a map can be changed by a natural equivalence to restrict to any map
equivalent to its restriction.

## Main results

* `InfinityCat.nerve_cylinder_ext_start`
* `InfinityCat.AreNaturallyEquivalentOver.exists_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.Rectification (nerve_δ_two_eq_δ_one)

namespace InfinityCat

noncomputable section

variable {B X : SSet.{u}} {C : Type u} [Category.{0} C]

/-- A map of a cylinder to a nerve is constant if it is so along the vertices and the map at time
`0` is given. -/
theorem nerve_cylinder_ext_start (k : B ⊗ Δ[1] ⟶ nerve C) (β : B ⟶ nerve C) (h₀ : ι₀ ≫ k = β)
    (hv : ∀ v : B _⦋0⦌, k.app (op ⦋1⦌) (B.σ 0 v, stdSimplex.objMk₁ (n := 1) 1) =
      (nerve C).σ 0 (β.app _ v)) :
    k = fst _ _ ≫ β := by
  refine nerve_cylinder_ext k β ?_ hv
  refine Rectification.nerve_hom_ext (I := C) fun x => ?_
  have hx : ∀ (i : Fin 3) (t : (Δ[1] : SSet.{u}) _⦋2⦌) (w : B _⦋2⦌) (x' : B _⦋1⦌)
      (s' : (Δ[1] : SSet.{u}) _⦋1⦌), B.δ i w = x' → (Δ[1] : SSet.{u}).δ i t = s' →
      (nerve C).δ i (k.app (op ⦋2⦌) ((w, t) : (B ⊗ Δ[1] : SSet.{u}) _⦋2⦌)) = k.app _ (x', s') := by
    rintro i t w _ _ rfl rfl
    exact (NatTrans.naturality_apply k (SimplexCategory.δ i).op
      ((w, t) : (B ⊗ Δ[1] : SSet.{u}) _⦋2⦌)).symm
  let m : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objMk₁ 1
  let t : (Δ[1] : SSet.{u}) _⦋2⦌ := (Δ[1] : SSet.{u}).σ 1 m
  let t' : (Δ[1] : SSet.{u}) _⦋2⦌ := (Δ[1] : SSet.{u}).σ 0 m
  -- the diagonal is the edge at time `1`
  have h₁ : k.app _ (x, stdSimplex.const 1 1 _) = k.app _ (x, m) := by
    let T : (nerve C) _⦋2⦌ := k.app _ ((B.σ 0 x, t) : (B ⊗ Δ[1] : SSet.{u}) _⦋2⦌)
    have h₂ : (nerve C).δ 2 T = (nerve C).σ 0 (β.app _ (B.δ 1 x)) :=
      (hx 2 t (B.σ 0 x) (B.σ 0 (B.δ 1 x)) m
        (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) x)
        (δ_comp_σ_succ_apply (i := (1 : Fin 2)) _)).trans (hv _)
    have e := nerve_two_eq_σ_zero h₂
    refine (hx 0 t (B.σ 0 x) x (stdSimplex.const 1 1 _)
      (δ_comp_σ_self_apply (i := (0 : Fin 2)) x)
      (stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)).symm.trans ?_
    refine (congrArg ((nerve C).δ 0) e).trans ((δ_comp_σ_self_apply (i := (0 : Fin 2)) _).trans ?_)
    exact hx 1 t (B.σ 0 x) x m (δ_comp_σ_succ_apply (i := (0 : Fin 2)) x)
      (δ_comp_σ_self_apply (i := (1 : Fin 2)) _)
  -- the diagonal is the edge at time `0`
  have h₂ : k.app _ (x, stdSimplex.const 1 0 _) = k.app _ (x, m) := by
    have hd : (nerve C).δ 0 (k.app _ ((B.σ 1 x, t') : (B ⊗ Δ[1] : SSet.{u}) _⦋2⦌)) =
        (nerve C).σ 0 (β.app _ (B.δ 0 x)) :=
      (hx 0 t' (B.σ 1 x) (B.σ 0 (B.δ 0 x)) m
        (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl x)
        (δ_comp_σ_self_apply (i := (0 : Fin 2)) _)).trans (hv _)
    refine (hx 2 t' (B.σ 1 x) x (stdSimplex.const 1 0 _)
      (δ_comp_σ_succ_apply (i := (1 : Fin 2)) x)
      (stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)).symm.trans ?_
    exact (nerve_δ_two_eq_δ_one hd).trans (hx 1 t' (B.σ 1 x) x m
      (δ_comp_σ_self_apply (i := (1 : Fin 2)) x) (δ_comp_σ_succ_apply (i := (0 : Fin 2)) _))
  exact h₁.trans (h₂.symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋1⦌)) x))

/-- A natural equivalence over a nerve on a simplicial subset, from the restriction of a map,
extends to one from the map. -/
theorem AreNaturallyEquivalentOver.exists_extension [Quasicategory X] {π : X ⟶ nerve C}
    {W : B.Subcomplex} {g : B ⟶ X} {w : (W : SSet.{u}) ⟶ X}
    (h : AreNaturallyEquivalentOver π (W.ι ≫ g) w) :
    ∃ g' : B ⟶ X, AreNaturallyEquivalentOver π g g' ∧ W.ι ≫ g' = w := by
  classical
  have := h.innerFibration
  obtain ⟨H, h₀, h₁, hπ, hH⟩ := h.exists_invertibleTransformation
  let V₀ : B.Subcomplex :=
    { obj := fun d => {x | ∃ v : B _⦋0⦌, v ∉ W.obj _ ∧
        x = B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op v}
      map := fun {d d'} a => by
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨v, hv, (B.map_comp_apply _ a v).symm.trans (congrArg (fun k => B.map k v)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))⟩ }
  have hdisj : ∀ d (x : B.obj d), x ∈ W.obj d → x ∉ V₀.obj d := by
    rintro d _ hx ⟨v, hv, rfl⟩
    refine hv ?_
    have : B.map (SimplexCategory.const ⦋0⦌ d.unop 0).op
        (B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op v) ∈ W.obj (op ⦋0⦌) :=
      W.map (SimplexCategory.const ⦋0⦌ d.unop 0).op hx
    rwa [← B.map_comp_apply, show (SimplexCategory.const d.unop ⦋0⦌ 0).op ≫
      (SimplexCategory.const ⦋0⦌ d.unop 0).op = 𝟙 _ from
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _), B.map_id_apply] at this
  let R : (B ⊗ Δ[1] : SSet.{u}).Subcomplex := W.preimage (fst _ _)
  let S : (B ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    { obj := fun d => {z | z.1 ∈ V₀.obj d ∨ ∀ l, stdSimplex.asOrderHom z.2 l = 0}
      map := fun a _ hz => hz.imp (fun h => V₀.map a h) fun h l => h (a.unop.toOrderHom l) }
  obtain ⟨φ, hφR, hφS⟩ := exists_glue R S
    ((W ⊔ V₀).unionProd (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)) (by
      rintro d z (⟨-, hz⟩ | ⟨hz, -⟩)
      · refine Or.inr (Or.inr fun l => ?_)
        by_contra hl
        refine hz (Set.eq_univ_of_forall fun c => ?_)
        fin_cases c
        · exact Or.inr rfl
        · exact Or.inl ⟨l, by
            generalize stdSimplex.asOrderHom z.2 l = a at hl
            fin_cases a
            · exact absurd rfl hl
            · rfl⟩
      · exact hz.imp id Or.inl)
    ((Subfunctor.lift (R.ι ≫ fst _ _) (by
        rintro d _ ⟨z, rfl⟩
        exact z.2) : (R : SSet.{u}) ⟶ W) |>
      fun r => lift r (R.ι ≫ snd _ _) ≫ H)
    (S.ι ≫ fst _ _ ≫ g) (fun d z hR hS => by
      have hz : ∀ l, stdSimplex.asOrderHom z.2 l = 0 := hS.resolve_left (hdisj d _ hR)
      show H.app d ((⟨z.1, hR⟩ : (W : SSet.{u}).obj d), z.2) = g.app d z.1
      rw [show z.2 = stdSimplex.const 1 0 d from stdSimplex.ext _ _ hz]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) ⟨z.1, hR⟩)
  have hmem : ∀ b : B _⦋0⦌, b ∉ W.obj _ → B.σ 0 b ∈ V₀.obj (op ⦋1⦌) := fun b hb =>
    ⟨b, hb, congrArg (fun k => B.map k b) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ _))⟩
  have hvi : IsVerticallyInvertible φ := fun b e hbe => by
    by_cases hb : b ∈ W.obj _
    · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
        (hφR _ _ hbe (W.map (SimplexCategory.σ 0).op hb)).symm
        (isEquivalenceEdge_cylinder ((isInvertibleTransformation_iff_edges H).1 hH ⟨b, hb⟩) e)
    · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
        ((hφS _ _ hbe (Or.inl (hmem b hb))).trans
          (NatTrans.naturality_apply g (SimplexCategory.σ 0).op b)).symm
        (isEquivalenceEdge_σ (g.app _ b))
  obtain ⟨G, hG, hGe⟩ := exists_extension_horn hasEquivalenceHornFillers (W ⊔ V₀) 0 φ hvi
  have hval : ∀ d (z : (B ⊗ Δ[1] : SSet.{u}).obj d) (hz), G.app d z = φ.app d ⟨z, hz⟩ :=
    fun d z hz => ConcreteCategory.congr_hom (NatTrans.congr_app hG d) ⟨z, hz⟩
  have hW : ∀ d (z : (B ⊗ Δ[1] : SSet.{u}).obj d) (hz : z.1 ∈ W.obj d),
      G.app d z = H.app d ((⟨z.1, hz⟩ : (W : SSet.{u}).obj d), z.2) := fun d z hz =>
    (hval d z (Or.inr ⟨Or.inl hz, trivial⟩)).trans (hφR d _ _ hz)
  have hG₀ : ι₀ ≫ G = g := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have hx : ((x, stdSimplex.const 1 0 d) : (B ⊗ Δ[1] : SSet.{u}).obj d) ∈ S.obj d :=
      Or.inr fun _ => rfl
    refine (hval d _ (Or.inl ⟨trivial, fun hs => ?_⟩)).trans (hφS d _ _ hx)
    obtain ⟨l, hl⟩ | hl := Set.eq_univ_iff_forall.1 hs 1
    · exact absurd hl (by decide : (0 : Fin 2) ≠ 1)
    · exact absurd hl (by decide : (1 : Fin 2) ≠ 0)
  refine ⟨ι₁ ≫ G, areNaturallyEquivalentOver_of_transformation G hG₀ rfl ?_
    ((isInvertibleTransformation_iff_edges G).2 fun b => hGe b _), ?_⟩
  · refine nerve_cylinder_ext_start (G ≫ π) (g ≫ π) (by rw [← Category.assoc, hG₀]) fun b => ?_
    by_cases hb : b ∈ W.obj _
    · show π.app _ (G.app _ _) = _
      rw [hW _ (B.σ 0 b, _) (show B.σ 0 b ∈ W.obj (op ⦋1⦌) from W.map (SimplexCategory.σ 0).op hb)]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hπ (op ⦋1⦌)) _).trans ?_
      exact σ_naturality_apply (g ≫ π) 0 b
    · show π.app _ (G.app _ _) = _
      refine (congrArg (π.app _) ((hval _ (B.σ 0 b, _)
        (Or.inr ⟨Or.inr (hmem b hb), trivial⟩)).trans
          (hφS _ _ _ (Or.inl (hmem b hb))))).trans ?_
      exact σ_naturality_apply (g ≫ π) 0 b
  · rw [← h₁]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact hW d _ x.2

end

end InfinityCat
