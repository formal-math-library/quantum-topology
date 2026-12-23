import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.AffineMorphism.CoproductWith
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothLifts
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartPointArrows
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSmooth
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift

/-!
# Smooth points see only `π₀` of the target

In a left fibration over animated algebras a smooth edge has exactly one map out of its end for
each map out of its start and compatible map on `π₀`.  So the maps from a smooth point of a
prestack to two points that are joined by a map bijective on `π₀` are the same.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.2, 1.5 and 4.1.

## Main results

* `DerivedGeometry.existsUnique_comp_of_liftsInitialHorn`: maps out of an edge that lifts horns.
* `DerivedGeometry.existsUnique_comp_of_isSmooth`: maps out of a smooth edge.
* `DerivedGeometry.Prestack.bijective_comp_of_isSmoothPoint`: the statement for smooth points.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace CategoryTheory

variable {C D : Type*} [Category C] [Category D] (P : C ⥤ D)

/-- Unique extension along a map passes to a map that differs from it by isomorphisms. -/
theorem existsUnique_comp_of_conj {x y x' y' z : C} (e : x ⟶ y) (e' : x' ⟶ y') (i : x' ⟶ x)
    (j : y ⟶ y') [IsIso i] [IsIso j] (he : e' = i ≫ e ≫ j)
    (H : ∀ (f : x' ⟶ z) (v : P.obj y' ⟶ P.obj z), P.map e' ≫ v = P.map f →
      ∃! t, e' ≫ t = f ∧ P.map t = v)
    (f : x ⟶ z) (v : P.obj y ⟶ P.obj z) (h : P.map e ≫ v = P.map f) :
    ∃! t, e ≫ t = f ∧ P.map t = v := by
  subst he
  obtain ⟨t, ⟨ht₁, ht₂⟩, hu⟩ := H (i ≫ f) (inv (P.map j) ≫ v) (by
    simp only [Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, h])
  refine ⟨j ≫ t, ⟨(cancel_epi i).1 (by simpa using ht₁), ?_⟩, fun s hs => ?_⟩
  · rw [Functor.map_comp, ht₂, IsIso.hom_inv_id_assoc]
  · rw [← hu (inv j ≫ s) ⟨by simp [hs.1], by simp [hs.2]⟩, IsIso.hom_inv_id_assoc]

/-- If maps out of `d` are pairs of maps out of `c` and `p`, and are given by a map out of `p` and
its image under `P`, composing with a map that `P` makes invertible is bijective on the maps from
`c` to `p`. -/
theorem bijective_comp_of_coproduct {c p d w : C} (a : c ⟶ d) (b : p ⟶ d) (r : p ⟶ w)
    [IsIso (P.map r)] (hcop : ∀ z (p₁ : c ⟶ z) (p₂ : p ⟶ z), ∃! t, a ≫ t = p₁ ∧ b ≫ t = p₂)
    (hext : ∀ z (f : p ⟶ z) (v : P.obj d ⟶ P.obj z), P.map b ≫ v = P.map f →
      ∃! t, b ≫ t = f ∧ P.map t = v) :
    Function.Bijective fun g : c ⟶ p => g ≫ r := by
  refine ⟨fun g₁ g₂ hg => ?_, fun f => ?_⟩
  · obtain ⟨t₁, ⟨hta, htb⟩, -⟩ := hcop p g₁ (𝟙 _)
    obtain ⟨t₂, ⟨hsa, hsb⟩, -⟩ := hcop p g₂ (𝟙 _)
    have heq : t₁ ≫ r = t₂ ≫ r := (hcop w (g₁ ≫ r) r).unique
      ⟨by rw [reassoc_of% hta], by rw [reassoc_of% htb]⟩
      ⟨by rw [reassoc_of% hsa]; exact hg.symm, by rw [reassoc_of% hsb]⟩
    have hP : P.map t₁ = P.map t₂ := by
      rw [← cancel_mono (P.map r), ← P.map_comp, ← P.map_comp, heq]
    obtain rfl : t₁ = t₂ := (hext p (𝟙 _) (P.map t₁) (by rw [← P.map_comp, htb])).unique
      ⟨htb, rfl⟩ ⟨hsb, hP.symm⟩
    exact hta.symm.trans hsa
  · obtain ⟨t, ⟨hta, htb⟩, -⟩ := hcop w f r
    obtain ⟨s, ⟨hsb, hsP⟩, -⟩ := hext p (𝟙 _) (P.map t ≫ inv (P.map r)) (by
      rw [← Category.assoc, ← P.map_comp, htb, IsIso.hom_inv_id, P.map_id])
    obtain rfl : s ≫ r = t := (hext w r (P.map t) (by rw [← P.map_comp, htb])).unique
      ⟨by rw [reassoc_of% hsb], by rw [P.map_comp, hsP]; simp⟩ ⟨htb, rfl⟩
    exact ⟨a ≫ s, (Category.assoc _ _ _).trans hta⟩

end CategoryTheory

namespace InfinityCat

variable {X B S : SSet.{u}}

/-- Horns that lift for the base lift for a left fibration over it. -/
theorem LiftsInitialHorn.comp_leftFibration {q : X ⟶ B} (hq : leftFibrations q) {π : B ⟶ S}
    {n : ℕ} {e : X _⦋1⦌} (he : LiftsInitialHorn π n (q.app _ e)) :
    LiftsInitialHorn (q ≫ π) n e := by
  intro σ₀ τ h₀ he₀
  obtain ⟨σ', h₁, h₂⟩ := he (σ₀ ≫ q) τ ((Category.assoc _ _ _).trans h₀) (congrArg (q.app _) he₀)
  have := hq _ (leftHornInclusions.intro (n := n + 1) (0 : Fin (n + 3)) (Fin.last_pos))
  have sq : CommSq σ₀ Λ[n + 2, 0].ι q σ' := ⟨h₁.symm⟩
  exact ⟨sq.lift, sq.fac_left, by rw [← Category.assoc, sq.fac_right, h₂]⟩

end InfinityCat

namespace DerivedGeometry

section Edge

variable {k : Type u} [CommRing k] {B X : SSet.{u + 1}} [Quasicategory X]
  (π : B ⟶ nerve (CommAlgCat.{u} k)) (q : X ⟶ B) [InnerFibration (q ≫ π)]

omit [InnerFibration (q ≫ π)] in
/-- Classes with one map of rings have one image in the nerve. -/
theorem imageClass_eq_of_map_eq {y z : X _⦋0⦌} {t t' : hoObj y ⟶ hoObj z}
    (h : (pointRingFunctor π q).map t = (pointRingFunctor π q).map t') :
    (hoFunctor.map (q ≫ π)).toFunctor.map t = (hoFunctor.map (q ≫ π)).toFunctor.map t' := by
  obtain ⟨η, rfl⟩ := TwoCells.exists_homMk_eq t
  obtain ⟨η', rfl⟩ := TwoCells.exists_homMk_eq t'
  rw [pointRingFunctor_map_homMk, pointRingFunctor_map_homMk] at h
  exact congrArg (fun d => homMk (Edge.toTruncated d)) (nerve.homEquiv.injective h)

/-- **Maps out of an edge along which horns lift** are given by a map out of its start and a map
of rings. -/
theorem existsUnique_comp_of_liftsInitialHorn {x y z : X _⦋0⦌} (e : Edge x y)
    (he : ∀ n ≤ 1, LiftsInitialHorn (q ≫ π) n e.edge) (f : hoObj x ⟶ hoObj z)
    (v : pointRing π q y ⟶ pointRing π q z)
    (h : (pointRingFunctor π q).map (homMk e.toTruncated) ≫ v = (pointRingFunctor π q).map f) :
    ∃! t : hoObj y ⟶ hoObj z, homMk e.toTruncated ≫ t = f ∧
      (pointRingFunctor π q).map t = v := by
  obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq f
  rw [pointRingFunctor_map_homMk, pointRingFunctor_map_homMk] at h
  obtain ⟨α, hα⟩ := exists_ihomEdge_eq e.edge
  obtain ⟨β, hβ⟩ := exists_ihomEdge_eq c.edge
  let comp := fun γ : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌ =>
    MapEdge.component (evalHomotopy X (𝟙 _))
      (ι₀_evalHomotopy (C := X) (𝟙 (Δ[1] : SSet.{u + 1})))
      (ι₁_evalHomotopy (C := X) (𝟙 (Δ[1] : SSet.{u + 1}))) γ
  have hc : ∀ γ, (comp γ).edge = ihomEdge γ := component_evalHomotopy
  obtain rfl : (arrowEnd X 0).app _ α = x :=
    (comp α).src_eq.symm.trans ((congrArg _ ((hc α).trans hα)).trans e.src_eq)
  obtain rfl : (arrowEnd X 1).app _ α = y :=
    (comp α).tgt_eq.symm.trans ((congrArg _ ((hc α).trans hα)).trans e.tgt_eq)
  have hA : (arrowEnd X 0).app _ β = (arrowEnd X 0).app _ α :=
    (comp β).src_eq.symm.trans ((congrArg _ ((hc β).trans hβ)).trans c.src_eq)
  obtain rfl : (arrowEnd X 1).app _ β = z :=
    (comp β).tgt_eq.symm.trans ((congrArg _ ((hc β).trans hβ)).trans c.tgt_eq)
  have hcong : ∀ {a a' b : X _⦋0⦌} (u : Edge a b) (u' : Edge a' b) (hab : a = a'),
      u.edge = u'.edge → homMk u.toTruncated =
        eqToHom (congrArg hoObj hab) ≫ homMk u'.toTruncated := by
    rintro a _ b u u' rfl huv
    obtain rfl := Edge.ext huv
    exact (Category.id_comp _).symm
  obtain rfl : e = comp α := Edge.ext ((hc α).trans hα).symm
  have hc' := hcong c (comp β) hA.symm ((hc β).trans hβ).symm
  have hlift : LiftsArrowMaps (q ≫ π) (hoObj α) :=
    liftsArrowMaps_of_liftsInitialHorn.{u + 1, u} α fun n hn => by rw [hα]; exact he n hn
  let b := (nerve.homEquiv (C := CommAlgCat.{u} k)).symm v
  obtain ⟨g₀, ⟨s⟩⟩ := InfinityCat.exists_compStruct ((comp α).map (q ≫ π)) b
  obtain rfl : g₀ = c.map (q ≫ π) := nerve.homEquiv.injective
    ((nerve.homEquiv_comp s).symm.trans
      ((congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ v)).trans h))
  obtain ⟨m, hm₀, hm₁⟩ := hlift.1 (hoObj β) (eqToHom (congrArg hoObj hA.symm))
    (homMk b.toTruncated) (by
      refine ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩).trans ?_
      rw [← Functor.map_comp]
      exact congrArg (hoFunctor.map (q ≫ π)).toFunctor.map hc')
  refine ⟨(hoFunctor.map (arrowEnd X 1)).toFunctor.map m, ⟨?_, ?_⟩, fun t ht => ?_⟩
  · refine ((arrowHom X).naturality m).symm.trans ?_
    rw [hm₀]
    exact hc'.symm
  · obtain ⟨η, hη⟩ := TwoCells.exists_homMk_eq ((hoFunctor.map (arrowEnd X 1)).toFunctor.map m)
    rw [← hη]
    rw [← hη] at hm₁
    refine (pointRingFunctor_map_homMk π q η).trans ?_
    exact (congrArg nerve.homEquiv (edge_eq_of_homMk_eq.{u + 1, u} (η.map (q ≫ π)) b hm₁)).trans
      (Equiv.apply_symm_apply _ v)
  · obtain ⟨m', hm'₀, hm'₁⟩ := exists_map_arrows_of_comm (A := hoObj α) (A' := hoObj β)
      (eqToHom (congrArg hoObj hA.symm)) t (ht.1.trans hc')
    have htm : (pointRingFunctor π q).map t = v := ht.2
    obtain ⟨η, rfl⟩ := TwoCells.exists_homMk_eq t
    refine hm'₁.symm.trans (congrArg (hoFunctor.map (arrowEnd X 1)).toFunctor.map
      (hlift.2 _ m' m (hm'₀.trans hm₀.symm) ?_))
    rw [hm'₁, hm₁]
    rw [pointRingFunctor_map_homMk] at htm
    exact congrArg (fun d => homMk (Edge.toTruncated d))
      (nerve.homEquiv.injective (htm.trans (Equiv.apply_symm_apply _ v).symm))

end Edge

namespace animatedAlgebras

variable {k : Type u} [Field k] [CharZero k]

/-- **A smooth edge differs by invertible edges from one along which horns lift** over `π₀`. -/
theorem exists_conj_liftsInitialHorn_of_isSmooth (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A C : (animatedAlgebras k) _⦋0⦌} (e : Edge A C) (he : IsSmooth e.edge) :
    ∃ (A' C' : (animatedAlgebras k) _⦋0⦌) (e' : Edge A' C') (i : Edge A' A) (j : Edge C C'),
      InfinityCat.IsInvertibleEdge i ∧ InfinityCat.IsInvertibleEdge j ∧
        homMk e'.toTruncated =
          homMk i.toTruncated ≫ homMk e.toTruncated ≫ homMk j.toTruncated ∧
        ∀ n ≤ 1, LiftsInitialHorn (piZero k) n e'.edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨f, hf⟩ := exists_ihomEdge_eq e.edge
  have hf' : IsSmooth (SSet.yonedaEquiv (SSet.homOfVertex f)) := by
    rw [← ihomEdge_eq_yonedaEquiv_homOfVertex, hf]
    exact he
  obtain ⟨R, E, GA, α, hnull, hα, ⟨i⟩⟩ := exists_iso_algebraEdge_of_isSmooth hT f hf'
  obtain ⟨p, j, hp, hj, h⟩ := exists_invertible_square_of_iso i.symm e
    ((algebraEdge (R := R) (S := E.semifreeTotal) E.incl).map (toAnimated k)) hf hα
  refine ⟨_, _, _, p, j, hp, hj, h, fun n hn => ?_⟩
  exact InfinityCat.IsEquivalence.liftsInitialHorn_app.{u + 1, u} hT toAnimatedPiZeroIso
    (fun e => naturalOnEdges_toAnimatedPiZeroIso e)
    (CellExtension.liftsInitialHorn GA hnull hn)

end animatedAlgebras

variable {k : Type u} [Field k] [CharZero k] {X : SSet.{u + 1}} [Quasicategory X]
  {q : X ⟶ animatedAlgebras k}

/-- **Maps out of a smooth edge** in a left fibration over animated algebras are given by a map
out of its start and a compatible map on `π₀`. -/
theorem existsUnique_comp_of_isSmooth (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hq : leftFibrations q) {x y z : X _⦋0⦌} (b : Edge x y)
    (hb : animatedAlgebras.IsSmooth (q.app _ b.edge)) (f : hoObj x ⟶ hoObj z)
    (v : pointRing (animatedAlgebras.piZero k) q y ⟶ pointRing (animatedAlgebras.piZero k) q z)
    (h : (pointRingFunctor (animatedAlgebras.piZero k) q).map (homMk b.toTruncated) ≫ v =
      (pointRingFunctor (animatedAlgebras.piZero k) q).map f) :
    ∃! t : hoObj y ⟶ hoObj z, homMk b.toTruncated ≫ t = f ∧
      (pointRingFunctor (animatedAlgebras.piZero k) q).map t = v := by
  have := animatedAlgebras.quasicategory k
  have := InfinityCat.innerFibration_of_quasicategory_nerve (D := CommAlgCat.{u} k)
    (q ≫ animatedAlgebras.piZero k)
  obtain ⟨A', C', e', i, j, hi, hj, he', hlift⟩ :=
    animatedAlgebras.exists_conj_liftsInitialHorn_of_isSmooth hT (b.map q) hb
  -- the edge is moved to one over the model
  obtain ⟨a₀, ha₀⟩ := hq.exists_edge_to_of_invertible x i.edge i.tgt_eq
    ((InfinityCat.isInvertibleEdge_iff_edge i).1 hi)
  have hax : q.app _ (X.δ 1 a₀) = A' := by rw [δ_naturality_apply, ha₀.2]; exact i.src_eq
  let a : Edge (X.δ 1 a₀) x := Edge.mk a₀ rfl ha₀.1
  obtain ⟨y₁, c, hy₁, hc⟩ := hq.exists_edge_lift y j
  obtain ⟨y₂, b', hy₂, hb'⟩ := hq.exists_edge_lift (X.δ 1 a₀) (e'.ofEq hax.symm rfl)
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (homMk a.toTruncated ≫ homMk b.toTruncated ≫ homMk c.toTruncated)
  let g' : Edge A' C' := (g.map q).ofEq hax hy₁
  have hgB : homMk g'.toTruncated = homMk e'.toTruncated := by
    have hmap := congrArg (hoFunctor.map q).toFunctor.map hg
    replace hmap := hmap.trans (((hoFunctor.map q).toFunctor.map_comp _ _).trans
      (congrArg (_ ≫ ·) ((hoFunctor.map q).toFunctor.map_comp _ _)))
    have key : ∀ {x₁ x₂ x₃ x₄ x₁' x₄' : (animatedAlgebras k) _⦋0⦌} (u : Edge x₁ x₂)
        (w : Edge x₂ x₃) (r : Edge x₃ x₄) (t : Edge x₁ x₄) (t' : Edge x₁' x₄')
        (u' : Edge x₁' x₂) (r' : Edge x₃ x₄'), x₁' = x₁ → x₄' = x₄ → u'.edge = u.edge →
          r'.edge = r.edge → t'.edge = t.edge →
          homMk t.toTruncated = homMk u.toTruncated ≫ homMk w.toTruncated ≫ homMk r.toTruncated →
          homMk t'.toTruncated =
            homMk u'.toTruncated ≫ homMk w.toTruncated ≫ homMk r'.toTruncated := by
      intro _ _ _ _ _ _ u w r t t' u' r' h₁ h₄ hu hr ht H
      subst h₁ h₄
      rw [Edge.ext hu, Edge.ext hr, Edge.ext ht]
      exact H
    exact (key (a.map q) (b.map q) (c.map q) (g.map q) g' i j hax.symm hy₁.symm ha₀.2.symm
      hc.symm rfl hmap).trans he'.symm
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff g' (Edge.id C') e').2
    ((congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id
      (V := (truncation 2).obj (animatedAlgebras k)) C')).trans ((Category.comp_id _).trans hgB))
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hq.exists_triangle g.edge b'.edge s.simplex
    (g.src_eq.trans b'.src_eq.symm) s.d₂ (s.d₁.trans hb'.symm)
  let m : Edge y₁ y₂ := Edge.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) hτ₂).trans g.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) hτ₁).trans b'.tgt_eq))
  have hmq : q.app _ m.edge = (animatedAlgebras k).σ 0 C' := by
    change q.app _ (X.δ 0 τ) = _
    rw [δ_naturality_apply, hτ, s.d₀, Edge.id_edge]
  have iso_of : ∀ {u w : X _⦋0⦌} (d : Edge u w),
      (animatedAlgebras k).IsInvertibleEdge (q.app _ d.edge) → IsIso (homMk d.toTruncated) :=
    fun d hd => (SSet.isInvertibleEdge_iff_isIso_homMk d).1 (hq.isInvertibleEdge_of_map hd)
  have := iso_of a (by
    show (animatedAlgebras k).IsInvertibleEdge (q.app _ a₀)
    rw [ha₀.2]; exact (InfinityCat.isInvertibleEdge_iff_edge i).1 hi)
  have := iso_of c (by rw [hc]; exact (InfinityCat.isInvertibleEdge_iff_edge j).1 hj)
  have := iso_of m (by
    rw [hmq]
    exact (InfinityCat.isInvertibleEdge_iff_edge (Edge.id C')).1
      (InfinityCat.isInvertibleEdge_id C'))
  refine existsUnique_comp_of_conj (pointRingFunctor (animatedAlgebras.piZero k) q)
    (homMk b.toTruncated) (homMk b'.toTruncated) (homMk a.toTruncated)
    (homMk c.toTruncated ≫ homMk m.toTruncated) ?_ (fun f v h => ?_) f v h
  · rw [← (TwoCells.nonempty_compStruct_iff g m b').1 ⟨Edge.CompStruct.mk τ hτ₂ rfl hτ₁⟩, hg]
    simp
  · exact existsUnique_comp_of_liftsInitialHorn _ q b' (fun n hn =>
      LiftsInitialHorn.comp_leftFibration hq (by rw [hb']; exact hlift n hn)) f v h

namespace Prestack

/-- **Smooth points see only `π₀` of the target**: composing with a map that is bijective on `π₀`
is bijective on the maps out of a smooth point. -/
theorem bijective_comp_of_isSmoothPoint (hT : InfinityCat.IsEquivalence (toAnimated k))
    {Y : Prestack k} {c p w : Y.points _⦋0⦌} (hc : IsSmoothPoint Y c) (r : hoObj p ⟶ hoObj w)
    [IsIso ((pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map r)] :
    Function.Bijective fun g : hoObj c ⟶ hoObj p => g ≫ r := by
  have := animatedAlgebras.quasicategory k
  have hq : leftFibrations Y.proj := Y.property
  have := hq.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨u₁, hu₁, e₁⟩ := exists_slice_vertex c
  obtain ⟨u₂, hu₂, e₂⟩ := exists_slice_vertex p
  obtain ⟨v, a₁, b₁, -, hb₁, hcop₁⟩ := IsAffineMorphismWith.exists_coproduct_leg
    Prestack.isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge hq
    (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _) hc hu₁ hu₂
  have key : ∀ {c₀ p₀ d : Y.points _⦋0⦌} (a : Edge c₀ d) (b : Edge p₀ d),
      c₀ = c → p₀ = p → animatedAlgebras.IsSmooth (Y.proj.app _ b.edge) →
      (∀ (z : Y.points _⦋0⦌) (p₁ : hoObj c₀ ⟶ hoObj z) (p₂ : hoObj p₀ ⟶ hoObj z),
        ∃! t, edgeClass a ≫ t = p₁ ∧ edgeClass b ≫ t = p₂) →
      Function.Bijective fun g : hoObj c ⟶ hoObj p => g ≫ r := by
    intro c₀ p₀ d a b h₁ h₂ hb hcop
    subst h₁ h₂
    exact bijective_comp_of_coproduct (pointRingFunctor (animatedAlgebras.piZero k) Y.proj)
      (edgeClass a) (edgeClass b) r (fun z => hcop z.as.as)
      fun z f v h => existsUnique_comp_of_isSmooth (z := z.as.as) hT hq b hb f v h
  exact key a₁ b₁ e₁ e₂ hb₁ hcop₁

end Prestack

end DerivedGeometry

end
