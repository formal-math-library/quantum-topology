import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PinnedFull
import Canon.Lemmas.HigherCat.PathHom

/-!
# Maps into homotopy fibre products of bisimplicial spaces

A map into a homotopy fibre product of bisimplicial spaces, formed level by level, is a pair of
maps and a map to the spaces of paths of the base which joins their images.

## Main definitions and results

* `FusionFieldTheory.pathRows`: the levelwise spaces of paths, with their ends `evRows`.
* `FusionFieldTheory.rowsPath`, `rowsMk`, `rows_hom_ext`: the universal property.
* `FusionFieldTheory.pairRows`: paths in a product.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

open HigherCat HigherCat.Bridge

noncomputable section

namespace FusionFieldTheory

/-- The functor to the levelwise spaces of paths. -/
def pathRows : SimplicialObject (SimplicialObject SSet.{u}) ⥤
    SimplicialObject (SimplicialObject SSet.{u}) :=
  (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringRight _ _ _).obj (ihom Δ[1]))

/-- An end of the paths of a bisimplicial space. -/
def evRows (i : Fin 2) (C : SimplicialObject (SimplicialObject SSet.{u})) :
    pathRows.obj C ⟶ C where
  app a :=
    { app := fun b => pathSpace.ev ((C.obj a).obj b) i
      naturality := fun _ _ θ => pathSpace.map_ev ((C.obj a).map θ) i }
  naturality _ _ φ := NatTrans.ext (funext fun b => pathSpace.map_ev ((C.map φ).app b) i)

/-- The ends of paths are natural. -/
theorem map_evRows (i : Fin 2) {C C' : SimplicialObject (SimplicialObject SSet.{u})}
    (γ : C ⟶ C') : pathRows.map γ ≫ evRows i C' = evRows i C ≫ γ :=
  NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
    pathSpace.map_ev ((γ.app a).app b) i))

variable {A B C X X' : SimplicialObject (SimplicialObject SSet.{u})} (f : A ⟶ C) (g : B ⟶ C)

/-- The path of a point of a homotopy fibre product. -/
def rowsPath : hoPullbackRows f g ⟶ pathRows.obj C where
  app a :=
    { app := fun b => hoPullback.path ((f.app a).app b) ((g.app a).app b)
      naturality := fun _ _ θ => hoPullback.map_path _ _ _ ((f.app a).naturality θ).symm
        ((g.app a).naturality θ).symm }
  naturality _ _ φ := NatTrans.ext (funext fun b => hoPullback.map_path _ _ _
    (congrArg (fun t => t.app b) (f.naturality φ)).symm
    (congrArg (fun t => t.app b) (g.naturality φ)).symm)

/-- The path starts at the image of the first projection. -/
theorem rowsPath_ev_zero : rowsPath f g ≫ evRows 0 C = hoPullbackRows.fst f g ≫ f :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => (hoPullback.condition₀ _ _).symm))

/-- The path ends at the image of the second projection. -/
theorem rowsPath_ev_one : rowsPath f g ≫ evRows 1 C = hoPullbackRows.snd f g ≫ g :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => (hoPullback.condition₁ _ _).symm))

variable {f g}

/-- Maps into homotopy fibre products with natural components are natural. -/
theorem mk_natural {P P' E F G E' F' G' : SSet.{u}} {e : E ⟶ G} {e' : F ⟶ G} {d : E' ⟶ G'}
    {d' : F' ⟶ G'} (k : P ⟶ P') {a : P ⟶ E} {b : P ⟶ F} {p : P ⟶ pathSpace G} {a' : P' ⟶ E'}
    {b' : P' ⟶ F'} {p' : P' ⟶ pathSpace G'} (h₀ : a ≫ e = p ≫ pathSpace.ev G 0)
    (h₁ : b ≫ e' = p ≫ pathSpace.ev G 1) (h₀' : a' ≫ d = p' ≫ pathSpace.ev G' 0)
    (h₁' : b' ≫ d' = p' ≫ pathSpace.ev G' 1) (α : E ⟶ E') (β : F ⟶ F') (γ : G ⟶ G')
    (hf : e ≫ γ = α ≫ d) (hg : e' ≫ γ = β ≫ d') (ea : k ≫ a' = a ≫ α) (eb : k ≫ b' = b ≫ β)
    (ep : k ≫ p' = p ≫ (ihom Δ[1]).map γ) :
    k ≫ hoPullback.mk a' b' p' h₀' h₁' =
      hoPullback.mk a b p h₀ h₁ ≫ hoPullback.map α β γ hf hg :=
  hoPullback.hom_ext (by simp [ea]) (by simp [eb]) (by simp [ep])

/-- A map into a homotopy fibre product from its three components. -/
def rowsMk (a : X ⟶ A) (b : X ⟶ B) (p : X ⟶ pathRows.obj C) (h₀ : a ≫ f = p ≫ evRows 0 C)
    (h₁ : b ≫ g = p ≫ evRows 1 C) : X ⟶ hoPullbackRows f g where
  app i :=
    { app := fun j => hoPullback.mk ((a.app i).app j) ((b.app i).app j) ((p.app i).app j)
        (congrArg (fun t => (t.app i).app j) h₀) (congrArg (fun t => (t.app i).app j) h₁)
      naturality := fun _ _ θ => mk_natural ((X.obj i).map θ) _ _ _ _ _ _ _
        ((f.app i).naturality θ).symm ((g.app i).naturality θ).symm ((a.app i).naturality θ)
        ((b.app i).naturality θ) ((p.app i).naturality θ) }
  naturality i i' φ := NatTrans.ext (funext fun j => mk_natural ((X.map φ).app j)
    (congrArg (fun t => (t.app i).app j) h₀) (congrArg (fun t => (t.app i).app j) h₁)
    (congrArg (fun t => (t.app i').app j) h₀) (congrArg (fun t => (t.app i').app j) h₁) _ _ _
    (congrArg (fun t => t.app j) (f.naturality φ)).symm
    (congrArg (fun t => t.app j) (g.naturality φ)).symm
    (congrArg (fun t => t.app j) (a.naturality φ)) (congrArg (fun t => t.app j) (b.naturality φ))
    (congrArg (fun t => t.app j) (p.naturality φ)))

variable {a : X ⟶ A} {b : X ⟶ B} {p : X ⟶ pathRows.obj C} (h₀ : a ≫ f = p ≫ evRows 0 C)
  (h₁ : b ≫ g = p ≫ evRows 1 C)

/-- The first component of a map into a homotopy fibre product. -/
theorem rowsMk_fst : rowsMk a b p h₀ h₁ ≫ hoPullbackRows.fst f g = a :=
  NatTrans.ext (funext fun i => NatTrans.ext (funext fun j => hoPullback.mk_fst _ _ _
    (congrArg (fun t => (t.app i).app j) h₀) (congrArg (fun t => (t.app i).app j) h₁)))

/-- The second component of a map into a homotopy fibre product. -/
theorem rowsMk_snd : rowsMk a b p h₀ h₁ ≫ hoPullbackRows.snd f g = b :=
  NatTrans.ext (funext fun i => NatTrans.ext (funext fun j => hoPullback.mk_snd _ _ _
    (congrArg (fun t => (t.app i).app j) h₀) (congrArg (fun t => (t.app i).app j) h₁)))

/-- The path component of a map into a homotopy fibre product. -/
theorem rowsMk_path : rowsMk a b p h₀ h₁ ≫ rowsPath f g = p :=
  NatTrans.ext (funext fun i => NatTrans.ext (funext fun j => hoPullback.mk_path _ _ _
    (congrArg (fun t => (t.app i).app j) h₀) (congrArg (fun t => (t.app i).app j) h₁)))

/-- Maps into a homotopy fibre product are equal when their components are. -/
theorem rows_hom_ext {u v : X ⟶ hoPullbackRows f g}
    (e₁ : u ≫ hoPullbackRows.fst f g = v ≫ hoPullbackRows.fst f g)
    (e₂ : u ≫ hoPullbackRows.snd f g = v ≫ hoPullbackRows.snd f g)
    (e₃ : u ≫ rowsPath f g = v ≫ rowsPath f g) : u = v :=
  NatTrans.ext (funext fun i => NatTrans.ext (funext fun j => hoPullback.hom_ext
    (congrArg (fun t => (t.app i).app j) e₁) (congrArg (fun t => (t.app i).app j) e₂)
    (congrArg (fun t => (t.app i).app j) e₃)))

section Maps

variable {A' B' C' : SimplicialObject (SimplicialObject SSet.{u})} {f' : A' ⟶ C'} {g' : B' ⟶ C'}
  (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C') (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g')

/-- The first component of a map of homotopy fibre products. -/
theorem rowsMap_fst :
    hoPullbackRows.map α β γ hf hg ≫ hoPullbackRows.fst f' g' = hoPullbackRows.fst f g ≫ α :=
  NatTrans.ext (funext fun i => NatTrans.ext (funext fun j => hoPullback.map_fst _ _ _
    (congrArg (fun t => (t.app i).app j) hf) (congrArg (fun t => (t.app i).app j) hg)))

/-- The second component of a map of homotopy fibre products. -/
theorem rowsMap_snd :
    hoPullbackRows.map α β γ hf hg ≫ hoPullbackRows.snd f' g' = hoPullbackRows.snd f g ≫ β :=
  NatTrans.ext (funext fun i => NatTrans.ext (funext fun j => hoPullback.map_snd _ _ _
    (congrArg (fun t => (t.app i).app j) hf) (congrArg (fun t => (t.app i).app j) hg)))

/-- The path component of a map of homotopy fibre products. -/
theorem rowsMap_path :
    hoPullbackRows.map α β γ hf hg ≫ rowsPath f' g' = rowsPath f g ≫ pathRows.map γ :=
  NatTrans.ext (funext fun i => NatTrans.ext (funext fun j => hoPullback.map_path _ _ _
    (congrArg (fun t => (t.app i).app j) hf) (congrArg (fun t => (t.app i).app j) hg)))

end Maps

/-- Paths of a product are natural. -/
theorem pair_comp_map {P K L K' L' : SSet.{u}} (p₁ : P ⟶ pathSpace K) (p₂ : P ⟶ pathSpace L)
    (k : K ⟶ K') (l : L ⟶ L') :
    pathSpace.pair p₁ p₂ ≫ (ihom Δ[1]).map (k ⊗ₘ l) =
      pathSpace.pair (p₁ ≫ (ihom Δ[1]).map k) (p₂ ≫ (ihom Δ[1]).map l) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, pathSpace.pair, pathSpace.pair,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right]
  ext : 1 <;> simp

/-- Pairs of natural paths are natural. -/
theorem pair_natural {P P' E F E' F' : SSet.{u}} (k : P ⟶ P') {p : P ⟶ pathSpace E}
    {q : P ⟶ pathSpace F} {p' : P' ⟶ pathSpace E'} {q' : P' ⟶ pathSpace F'} (α : E ⟶ E')
    (β : F ⟶ F') (hp : k ≫ p' = p ≫ (ihom Δ[1]).map α) (hq : k ≫ q' = q ≫ (ihom Δ[1]).map β) :
    k ≫ pathSpace.pair p' q' = pathSpace.pair p q ≫ (ihom Δ[1]).map (α ⊗ₘ β) := by
  rw [pathSpace.comp_pair, hp, hq, pair_comp_map]

variable {K L K' L' : SimplicialObject (SimplicialObject SSet.{u})}

/-- Paths in a product from paths in the factors. -/
def pairRows (p : X ⟶ pathRows.obj K) (q : X ⟶ pathRows.obj L) : X ⟶ pathRows.obj (K ⊗ L) where
  app i :=
    { app := fun j => pathSpace.pair ((p.app i).app j) ((q.app i).app j)
      naturality := fun _ _ θ => pair_natural ((X.obj i).map θ) ((K.obj i).map θ) ((L.obj i).map θ)
        ((p.app i).naturality θ) ((q.app i).naturality θ) }
  naturality _ _ φ := NatTrans.ext (funext fun j => pair_natural ((X.map φ).app j)
    ((K.map φ).app j) ((L.map φ).app j) (congrArg (fun t => t.app j) (p.naturality φ))
    (congrArg (fun t => t.app j) (q.naturality φ)))

/-- The ends of a pair of paths are the pairs of the ends. -/
theorem pairRows_ev (p : X ⟶ pathRows.obj K) (q : X ⟶ pathRows.obj L) (i : Fin 2) :
    pairRows p q ≫ evRows i (K ⊗ L) = lift (p ≫ evRows i K) (q ≫ evRows i L) :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => pathSpace.pair_ev _ _ i))

/-- Pairing paths commutes with maps before. -/
theorem comp_pairRows (k : X' ⟶ X) (p : X ⟶ pathRows.obj K) (q : X ⟶ pathRows.obj L) :
    k ≫ pairRows p q = pairRows (k ≫ p) (k ≫ q) :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => pathSpace.comp_pair _ _ _))

/-- Pairing paths commutes with maps after. -/
theorem pairRows_map (p : X ⟶ pathRows.obj K) (q : X ⟶ pathRows.obj L) (k : K ⟶ K')
    (l : L ⟶ L') :
    pairRows p q ≫ pathRows.map (k ⊗ₘ l) = pairRows (p ≫ pathRows.map k) (q ≫ pathRows.map l) :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => pair_comp_map _ _ _ _))

end FusionFieldTheory
