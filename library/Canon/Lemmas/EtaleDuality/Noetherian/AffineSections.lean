import Canon.Lemmas.EtaleDuality.Engine.AffineSite
import Canon.Lemmas.EtaleDuality.Noetherian.FreeSheaf

/-!
# Noetherian sheaves on the affine étale site

## Main result

* `EtaleDuality.AffineEtale.isNoetherianObject_of_sections`
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace EtaleDuality.AffineEtale

variable {X : Scheme.{u}} {R : Type u} [Ring R]
  {G : Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} R)}

/-- A sheaf of modules is noetherian, if finitely many sections over noetherian affine étale schemes
give all its nonzero sections, locally. -/
theorem isNoetherianObject_of_sections {ι : Type*} [Finite ι] {V : ι → X.AffineEtale}
    [∀ i, IsNoetherianRing (ring (V i))] (t : ∀ i, G.obj.obj (op (V i)))
    (h : ∀ (W : X.AffineEtale) (s : G.obj.obj (op W)) (w : PrimeSpectrum (ring W)),
      ∃ (Z : X.AffineEtale) (f : Z ⟶ W), w ∈ Set.range (PrimeSpectrum.comap (ringMap f).hom) ∧
        (G.obj.map f.op s = 0 ∨ ∃ (i : ι) (g : Z ⟶ V i), G.obj.map f.op s = G.obj.map g.op (t i))) :
    IsNoetherianObject ((Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} R)).functor.obj G) := by
  let E := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} R)
  let u := Scheme.AffineEtale.Spec X
  let F := E.functor.obj G
  let e (V : X.AffineEtale) : G.obj.obj (op V) ≅ F.obj.obj (op (u.obj V)) :=
    ((sheafToPresheaf _ _).mapIso (E.unitIso.app G)).app (op V)
  have he {V W : X.AffineEtale} (f : V ⟶ W) (s : G.obj.obj (op W)) :
      F.obj.map (u.map f).op ((e W).hom s) = (e V).hom (G.obj.map f.op s) :=
    congr($((E.unitIso.app G).hom.hom.naturality f.op) s).symm
  have (i : ι) : NoetherianSpace (u.obj (V i)).left :=
    inferInstanceAs (NoetherianSpace (PrimeSpectrum (ring (V i))))
  refine EtaleDuality.isNoetherianObject_of_sections (fun i ↦ (e (V i)).hom (t i)) fun W s w ↦ ?_
  obtain ⟨_, _, ⟨⟨W', a, b, rfl⟩⟩, z, rfl⟩ := (ComplementaryLemmas.mem_smallEtaleTopology_iff _).1
    (u.is_cover_of_isCoverDense X.smallEtaleTopology W) w
  obtain ⟨Z, f, ⟨z', hz⟩, h⟩ := h W' ((e W').inv (F.obj.map b.op s)) (a.left z)
  have hs : F.obj.map (u.map f ≫ b).op s =
      (e Z).hom (G.obj.map f.op ((e W').inv (F.obj.map b.op s))) := by
    rw [← he]
    simp
  refine ⟨u.obj Z, u.map f ≫ b, ⟨z', congrArg b.left hz⟩, ?_⟩
  rw [hs]
  obtain h | ⟨i, g, h⟩ := h
  · exact .inl (by rw [h, map_zero])
  · exact .inr ⟨i, u.map g, by rw [h, ← he]⟩

end EtaleDuality.AffineEtale
