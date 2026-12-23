/-
Paths of planes in a region of a chart are homotopic to tame ones.
-/
import Canon.Lemmas.FactorizationHomology.SmoothPaths.Proofs.PlanesSystem

/-!
# Paths of planes in a region of a chart

In a region of a chart the single embedded planes with the tame topology and with the compact-open
topology have equivalent fundamental groupoids.

## Main definitions

* `FactorizationHomology.Bridge.IsTamePath`: homotopic to a path for the tame topology.

## Main results

* `FactorizationHomology.Bridge.isEquivalence_forgetTame`
-/

open Set Function CategoryTheory Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {M : Surface.{u} false} [BoundarylessManifold M.corners M] {V : Set M}

/-- A path of planes in a region is homotopic to a path for the tame topology. -/
def IsTamePath {x y : regionPlanes M V} (p : Path x y) : Prop :=
  ∃ n : (⟨toTame x⟩ : FundamentalGroupoid (planesIn M V)) ⟶ ⟨toTame y⟩,
    (FundamentalGroupoid.map forgetTame).map n = pathClass p

theorem isTamePath_of_eq {x y : regionPlanes M V} (p : Path x y) (F : C(I, planesIn M V))
    (h : ∀ s, p s = forgetTame (F s)) : IsTamePath p := by
  have h0 : F 0 = toTame x := by rw [← p.source, h 0]; rfl
  have h1 : F 1 = toTame y := by rw [← p.target, h 1]; rfl
  refine ⟨pathClass ⟨F, h0, h1⟩, ?_⟩
  have e : p = (⟨F, h0, h1⟩ : Path (toTame x) (toTame y)).map forgetTame.continuous :=
    Path.ext (funext h)
  rw [e]
  rfl

/-- In a square with three tame sides the fourth is tame. -/
theorem IsTamePath.of_square {G : C(I × I, regionPlanes M V)} {a b c d : regionPlanes M V}
    {p : Path a b} {q : Path c d} {l : Path a c} {m : Path b d} (hp : IsTamePath p)
    (hq : IsTamePath q) (hm : IsTamePath m) (ep : ∀ t, p t = G (t, 0)) (eq : ∀ t, q t = G (t, 1))
    (el : ∀ s, l s = G (0, s)) (em : ∀ s, m s = G (1, s)) : IsTamePath l := by
  obtain ⟨np, hp⟩ := hp
  obtain ⟨nq, hq⟩ := hq
  obtain ⟨nm, hm⟩ := hm
  have h := pathClass_eq (Canon.trans_homotopic_trans_of_square G p q l m ep eq el em)
  rw [pathClass_trans, pathClass_trans] at h
  refine ⟨np ≫ nm ≫ inv nq, ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, ← Category.assoc]
  exact (IsIso.comp_inv_eq _).2 <| (congrArg₂ (· ≫ ·) hp hm).trans
    (h.trans (congrArg (pathClass l ≫ ·) hq.symm))

variable (χ : Surface.plane.{u} false ⟶ M)

/-- A path is tame when the maps of the coordinate are joined to tame ones. -/
theorem isTamePath_of_reads {f g : I → ℂ → ℂ}
    (h : Relation.ReflTransGen (TameHomotopic (embeddedPlane χ ⁻¹' V)) f g)
    (hg : IsTameInto (embeddedPlane χ ⁻¹' V) g) : ∀ {x y : regionPlanes M V} (p : Path x y),
      (∀ s v, embeddedPlane ((p s).1.1 0) v = embeddedPlane χ (f s v)) → IsTamePath p := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun p hp => isTamePath_of_eq p (intoRegion χ hg) fun s =>
      regionPlanes_ext fun v => (hp s v).trans (embeddedPlane_intoRegion χ hg s v).symm
  | head h₁ _ ih =>
    intro x y p hp
    obtain ⟨H, hH, h0, h1, hl, hr⟩ := h₁
    let G := planeFamily χ hH
    have hG : ∀ s v, embeddedPlane ((G s).1.1 0) v = embeddedPlane χ (H s v) :=
      embeddedPlane_planeFamily χ hH
    have e : ∀ s, p s = G (0, s) := fun s => regionPlanes_ext fun v => by rw [hp, hG, h0]
    let a : Path x (G (1, 0)) :=
      ⟨⟨fun s => G (s, 0), by fun_prop⟩, (e 0).symm.trans p.source, rfl⟩
    let b : Path y (G (1, 1)) :=
      ⟨⟨fun s => G (s, 1), by fun_prop⟩, (e 1).symm.trans p.target, rfl⟩
    let m : Path (G (1, 0)) (G (1, 1)) := ⟨⟨fun s => G (1, s), by fun_prop⟩, rfl, rfl⟩
    exact (isTamePath_of_eq a (intoRegion χ hl) fun s => rfl).of_square
      (isTamePath_of_eq b (intoRegion χ hr) fun s => rfl)
      (ih m fun s v => (hG (1, s) v).trans (by rw [h1])) (fun _ => rfl) (fun _ => rfl) e
        fun _ => rfl

/-- A functor of groupoids is full when joined values come from joined objects and, up to
isomorphism, all loops at the value of an object come from loops at it. -/
theorem full_of_loops {C D : Type*} [Groupoid C] [Groupoid D] (Φ : C ⥤ D)
    (h : ∀ a b, (Φ.obj a ⟶ Φ.obj b) → Nonempty (a ⟶ b))
    (h' : ∀ a, ∃ b, Nonempty (a ⟶ b) ∧ ∀ l : Φ.obj b ⟶ Φ.obj b, ∃ n, Φ.map n = l) :
    Φ.Full where
  map_surjective {a b} m := by
    obtain ⟨τ⟩ := h a b m
    obtain ⟨c, ⟨δ⟩, hc⟩ := h' a
    obtain ⟨n, hn⟩ := hc (inv (Φ.map δ) ≫ m ≫ inv (Φ.map τ) ≫ Φ.map δ)
    exact ⟨δ ≫ n ≫ inv δ ≫ τ, by simp [hn]⟩

variable (hV : V ⊆ range (embeddedPlane χ)) (hVo : IsOpen V)

include hV in
/-- Loops at a round plane are tame. -/
theorem isTamePath_of_round {b : planesIn M V} {c a : ℂ} (ha : a ≠ 0)
    (hb : ∀ v, embeddedPlane (b.1.planes.1 0) v = embeddedPlane χ (c + a * squeeze 1 v))
    (γ : Path (forgetTame b) (forgetTame b)) : IsTamePath γ := by
  have hr := isPlaneFamily_planeRead χ hV
  have h0 : planeRead χ ((γ 0).1.1 0) = fun v => c + a * squeeze 1 v := funext fun v => by
    rw [γ.source]
    exact (congrArg (embeddedPlaneChart χ) (hb v)).trans (embeddedPlaneChart_apply χ _)
  obtain ⟨g, hfg, hg⟩ := exists_isTameInto_of_loop (f := fun s => planeRead χ ((γ s).1.1 0))
    ⟨fun s => hr.embedding (γ s), fun s => hr.mem (γ s), hr.continuous.comp
      ((γ.continuous.comp continuous_fst).prodMk continuous_snd)⟩ ha h0
        (by rw [γ.source, γ.target])
  exact isTamePath_of_reads χ hfg hg γ fun s v => (embeddedPlane_planeRead
    (hV (embeddedPlane_mem_of_planesIn (toTame (γ s)).2 v))).symm

/-- The shadow of the discs of planes in a region of a chart, in the compact-open topology. -/
def regionShadow : C(regionPlanes M V, Canon.FramedPoints V 1) :=
  (chartShadow χ hV hVo).comp
    ((ContinuousMap.comp (regionHomeomorph (o := surfaceOrientation M) (r := 1) hVo : C(_, _)))
    (((DiscSystem.planesMap M).toMap 1).restrictPreimage
      (discsIn (surfaceOrientation M) fun _ : Fin 1 => V)))

include χ hV hVo in
/-- **In a region of a chart the tame topology and the compact-open topology on embedded planes have
equivalent fundamental groupoids.** -/
theorem isEquivalence_forgetTame :
    (FundamentalGroupoid.map (forgetTame : C(planesIn M V, regionPlanes M V))).IsEquivalence := by
  have hs : (FundamentalGroupoid.map (forgetTame (M := M) (V := V)) ⋙
      FundamentalGroupoid.map (regionShadow χ hV hVo)).IsEquivalence := by
    rw [← FundamentalGroupoid.map_comp]
    exact isEquivalence_planesShadow χ hV hVo
  obtain ⟨ε, hε⟩ := exists_margin (hVo.preimage (isOpenEmbedding_embeddedPlane χ).continuous)
  obtain ⟨ψ, ⟨K⟩⟩ := exists_roundRetract χ hV ε hε
  refine ⟨Functor.Faithful.of_comp _ (FundamentalGroupoid.map (regionShadow χ hV hVo)),
    full_of_loops _ (fun a b m => ?_) fun a => ⟨⟨roundSection χ hV ε hε (ψ a.as)⟩,
      ⟨pathClass (K.evalAt a.as)⟩, fun l => Quotient.inductionOn l (isTamePath_of_round χ hV
        (fitFraming_ne_zero χ hV ε hε (ψ a.as))
          (embeddedPlane_intoRegion χ (isTameInto_round χ hV ε hε) (ψ a.as)))⟩,
    ⟨fun y => ⟨⟨toTame y.as⟩, ⟨Iso.refl _⟩⟩⟩⟩
  obtain ⟨τ, -⟩ := (FundamentalGroupoid.map (forgetTame (M := M) (V := V)) ⋙
    FundamentalGroupoid.map (regionShadow χ hV hVo)).map_surjective (X := a) (Y := b)
      ((FundamentalGroupoid.map (regionShadow χ hV hVo)).map m)
  exact ⟨τ⟩

end FactorizationHomology.Bridge

end
