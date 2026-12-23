/-
The canonical isomorphisms between the functors of morphisms of families of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.PlaneFamilies
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.TrivialLoops
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskFunctor

/-!
# Canonical isomorphisms between morphisms of families of planes

For a functor on families that kills whiskered turns and whose projections from a family of planes
are jointly an equivalence, tame paths with the same ends act alike, so morphisms with the same
indices have canonically isomorphic functors, compatibly with composition.

## Main definitions

* `FactorizationHomology.Bridge.PlanesLaws`: the two hypotheses.
* `PlanesLaws.canon`: the canonical isomorphism.

## Main results

* `PlanesLaws.canon_hom_eq`, `PlanesLaws.canon_trans`: it is the isomorphism of every tame path,
  and composes.
* `PlanesLaws.canon_precomp`, `PlanesLaws.canon_postcomp`: it commutes with composition.
-/

universe u v u'

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {hC : ContinuousComp (Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false))}
  {P : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) → Prop}
  (F : DiskFunctor.{v, u'} hC P) (hP : ∀ n, P (planes.{u} n))

/-- The family of `n` planes as an object. -/
abbrev planesObj (hP : ∀ n, P (planes.{u} n)) (n : ℕ) : {D // P D} :=
  ⟨planes.{u} n, hP n⟩

/-- The functor of a morphism of families of planes. -/
abbrev planesMap {l n : ℕ} (φ : planes.{u} l ⟶ planes.{u} n) :
    F.obj (planesObj hP l) ⥤ F.obj (planesObj hP n) :=
  (F.map (planesObj hP l) (planesObj hP n)).obj ⟨φ⟩

/-- Whiskered turns act trivially and the projections of a family of planes are jointly an
equivalence. -/
structure PlanesLaws : Prop where
  killsTurns : ∀ m, KillsTurns (m := m) (F.map (planesObj hP m) (planesObj hP 1))
  isEquivalence_projections : ∀ n,
    (Functor.pi' fun j : Fin n => planesMap F hP (projectHom j)).IsEquivalence

namespace PlanesLaws

variable {F hP} (hF : PlanesLaws F hP) {l m n : ℕ}

include hF in
theorem map_eq_of_tame_one {φ ψ : planes.{u} l ⟶ planes.{u} 1} (p q : Path φ ψ)
    (hp : IsTameFamily fun t => p t) (hq : IsTameFamily fun t => q t) :
    (F.map (planesObj hP l) (planesObj hP 1)).map (pathClass p) =
      (F.map (planesObj hP l) (planesObj hP 1)).map (pathClass q) := by
  classical
  let S : Finset (Fin l) := Finset.univ.filter fun i => Fam.Hom.index φ i = some 0
  let ι : Fin S.card → Fin l := S.orderEmbOfFin rfl
  have hι : Function.Injective ι := (S.orderEmbOfFin rfl).injective
  have hin : ∀ j, Fam.Hom.index φ (ι j) = some 0 := fun j =>
    (Finset.mem_filter.1 (S.orderEmbOfFin_mem rfl j)).2
  have hout : ∀ i, (∀ j, ι j ≠ i) → Fam.Hom.index φ i = none := fun i hi => by
    by_contra hne
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
    have hmem : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i,
      hc.trans (congrArg some (Subsingleton.elim _ _))⟩
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact hi j hj
  have lift : ∀ (p : Path φ ψ), (IsTameFamily fun t => p t) → ∃ H : I → PlanesEmbedding S.card 1,
      IsTame H ∧ (∀ t j, complexMap (H t) j = planeMemberMap (p t) (ι j)) ∧
        ∀ t, p t = keepHom ι ≫ (H t).toHom := fun p hp => by
    have hi : ∀ t i, Fam.Hom.index (p t) i = Fam.Hom.index φ i := fun t i =>
      (hp.index_eq t 0 i).trans (congrArg (Fam.Hom.index · i) p.source)
    choose H hH hH' using fun t => exists_keepHom_comp (p t) hι
      (fun j => (hi t _).trans (hin j)) (fun i h => (hi t i).trans (hout i h))
    exact ⟨H, ⟨fun _ _ _ => Subsingleton.elim _ _, fun j => by simpa only [hH] using hp.continuous_map (ι j),
      fun j => by simpa only [hH] using hp.continuous_fderiv (ι j)⟩, hH, hH'⟩
  obtain ⟨H, hH, hHm, hHp⟩ := lift p hp
  obtain ⟨K, hK, hKm, hKq⟩ := lift q hq
  have hend : ∀ a b, p a = q b → H a = K b := fun a b e =>
    PlanesEmbedding.ext' (funext fun _ => Subsingleton.elim _ _) (funext fun j => by
      have h : complexMap (H a) j = complexMap (K b) j := by rw [hHm, hKm, e]
      funext x
      simpa [complexMap] using congrFun h (planeCoords.symm x))
  have cont : ∀ {H : I → PlanesEmbedding S.card 1}, IsTame H →
      Continuous fun t => (H t).toHom.{u} := fun {H} hH =>
    exists_path_of_maps (fun t i => (isTameFamily_toHom hH).index_eq t 0 i)
      (isTameFamily_toHom hH).continuous_map
  set e₀ := (H 0).toHom.{u}
  set e₁ := (H 1).toHom.{u}
  let p' : Path e₀ e₁ := ⟨⟨fun t => (H t).toHom, cont hH⟩, rfl, rfl⟩
  let q' : Path e₀ e₁ := ⟨⟨fun t => (K t).toHom, cont hK⟩,
    by show (K 0).toHom = _; rw [← hend 0 0 (p.source.trans q.source.symm)],
    by show (K 1).toHom = _; rw [← hend 1 1 (p.target.trans q.target.symm)]⟩
  have w : keepHom ι ≫ e₀ = φ := (hHp 0).symm.trans p.source
  have w' : keepHom ι ≫ e₁ = ψ := (hHp 1).symm.trans p.target
  have h : (F.map (planesObj hP S.card) (planesObj hP 1)).map (pathClass p') =
      (F.map (planesObj hP S.card) (planesObj hP 1)).map (pathClass q') :=
    map_eq_of_tame (hF.killsTurns S.card) p' q' hH hK (fun _ => rfl) (fun _ => rfl)
      (hend 0 0 (p.source.trans q.source.symm)) (hend 1 1 (p.target.trans q.target.symm))
  have hpp : pathPrecomp hC (keepHom ι) p' w w' = p :=
    Path.ext (funext fun t => (hHp t).symm)
  have hqq : pathPrecomp hC (keepHom ι) q' w w' = q :=
    Path.ext (funext fun t => (hKq t).symm)
  ext x
  have h1 := F.mapComp_right (D := planesObj hP l) (D' := planesObj hP S.card)
    (D'' := planesObj hP 1) (keepHom ι) p' w w' x
  have h2 := F.mapComp_right (D := planesObj hP l) (D' := planesObj hP S.card)
    (D'' := planesObj hP 1) (keepHom ι) q' w w' x
  rw [hpp] at h1
  rw [hqq] at h2
  have h3 := congrArg (fun a => NatTrans.app a
    ((planesMap F hP (keepHom ι)).obj x)) h
  exact (cancel_mono _).1 (h1.trans ((congrArg (_ ≫ ·) h3).trans h2.symm))

include hF in
theorem map_eq_of_tameFamily {φ ψ : planes.{u} l ⟶ planes.{u} n} (p q : Path φ ψ)
    (hp : IsTameFamily fun t => p t) (hq : IsTameFamily fun t => q t) :
    (F.map (planesObj hP l) (planesObj hP n)).map (pathClass p) =
      (F.map (planesObj hP l) (planesObj hP n)).map (pathClass q) := by
  have := hF.isEquivalence_projections n
  ext x
  refine (Functor.pi' fun j : Fin n => planesMap F hP (projectHom j)).map_injective
    (funext fun j => ?_)
  have h1 := F.mapComp_left (D := planesObj hP l) (D' := planesObj hP n)
    (D'' := planesObj hP 1) p (projectHom j) rfl rfl x
  have h2 := F.mapComp_left (D := planesObj hP l) (D' := planesObj hP n)
    (D'' := planesObj hP 1) q (projectHom j) rfl rfl x
  have h := congrArg (fun a => NatTrans.app a x) (hF.map_eq_of_tame_one
    (pathPostcomp hC p (projectHom j) rfl rfl) (pathPostcomp hC q (projectHom j) rfl rfl)
    (hp.comp (isTameFamily_const (projectHom j))) (hq.comp (isTameFamily_const (projectHom j))))
  exact (cancel_epi ((F.mapComp (D := planesObj hP l) (D' := planesObj hP n)
    (D'' := planesObj hP 1) φ (projectHom j) _ rfl).app x).hom).1
    (h1.symm.trans ((congrArg (· ≫ _) h).trans h2))

/-- The canonical isomorphism of morphisms with the same indices. -/
def canon (_hF : PlanesLaws F hP) (φ ψ : planes.{u} l ⟶ planes.{u} n)
    (h : ∀ i, Fam.Hom.index φ i = Fam.Hom.index ψ i) : planesMap F hP φ ≅ planesMap F hP ψ :=
  (F.map (planesObj hP l) (planesObj hP n)).mapIso
    (asIso (pathClass (exists_tamePath φ ψ h).choose))

/-- The canonical isomorphism is that of every tame path. -/
theorem canon_hom_eq {φ ψ : planes.{u} l ⟶ planes.{u} n}
    (h : ∀ i, Fam.Hom.index φ i = Fam.Hom.index ψ i) (p : Path φ ψ)
    (hp : IsTameFamily fun t => p t) :
    (hF.canon φ ψ h).hom = (F.map (planesObj hP l) (planesObj hP n)).map (pathClass p) :=
  hF.map_eq_of_tameFamily _ p (exists_tamePath φ ψ h).choose_spec hp

@[simp]
theorem canon_refl (φ : planes.{u} l ⟶ planes.{u} n) (h) :
    (hF.canon φ φ h).hom = 𝟙 _ := by
  rw [hF.canon_hom_eq h (Path.refl φ) (isTameFamily_const φ), pathClass_refl]
  exact CategoryTheory.Functor.map_id _ _

@[reassoc]
theorem canon_trans (φ ψ χ : planes.{u} l ⟶ planes.{u} n) (h h' h'') :
    (hF.canon φ ψ h).hom ≫ (hF.canon ψ χ h').hom = (hF.canon φ χ h'').hom := by
  have hp := (exists_tamePath φ ψ h).choose_spec
  have hq := (exists_tamePath ψ χ h').choose_spec
  rw [hF.canon_hom_eq h _ hp, hF.canon_hom_eq h' _ hq, hF.canon_hom_eq h'' _ (hp.trans hq),
    pathClass_trans]
  exact (CategoryTheory.Functor.map_comp _ _ _).symm

/-- The canonical isomorphism composed with a morphism on the left. -/
theorem canon_precomp (a : planes.{u} l ⟶ planes.{u} m) {b b' : planes.{u} m ⟶ planes.{u} n}
    {c c' : planes.{u} l ⟶ planes.{u} n} (w : a ≫ b = c) (w' : a ≫ b' = c') (h h')
    (x : F.obj (planesObj hP l)) :
    (hF.canon c c' h).hom.app x ≫ (F.mapComp (D := planesObj hP l) (D' := planesObj hP m)
        (D'' := planesObj hP n) a b' c' w').hom.app x =
      (F.mapComp (D := planesObj hP l) (D' := planesObj hP m) (D'' := planesObj hP n)
          a b c w).hom.app x ≫
        (hF.canon b b' h').hom.app ((planesMap F hP a).obj x) := by
  have hp := (exists_tamePath b b' h').choose_spec
  rw [hF.canon_hom_eq h (pathPrecomp hC a (exists_tamePath b b' h').choose w w')
    ((isTameFamily_const a).comp hp), hF.canon_hom_eq h' _ hp]
  exact F.mapComp_right (D := planesObj hP l) (D' := planesObj hP m) (D'' := planesObj hP n) a
    _ w w' x

/-- The canonical isomorphism composed with a morphism on the right. -/
theorem canon_postcomp {a a' : planes.{u} l ⟶ planes.{u} m} (b : planes.{u} m ⟶ planes.{u} n)
    {c c' : planes.{u} l ⟶ planes.{u} n} (w : a ≫ b = c) (w' : a' ≫ b = c') (h h')
    (x : F.obj (planesObj hP l)) :
    (hF.canon c c' h).hom.app x ≫ (F.mapComp (D := planesObj hP l) (D' := planesObj hP m)
        (D'' := planesObj hP n) a' b c' w').hom.app x =
      (F.mapComp (D := planesObj hP l) (D' := planesObj hP m) (D'' := planesObj hP n)
          a b c w).hom.app x ≫
        (planesMap F hP b).map ((hF.canon a a' h').hom.app x) := by
  have hp := (exists_tamePath a a' h').choose_spec
  rw [hF.canon_hom_eq h (pathPostcomp hC (exists_tamePath a a' h').choose b w w')
    (hp.comp (isTameFamily_const b)), hF.canon_hom_eq h' _ hp]
  exact F.mapComp_left (D := planesObj hP l) (D' := planesObj hP m) (D'' := planesObj hP n) _
    b w w' x

end PlanesLaws

end FactorizationHomology.Bridge

end
