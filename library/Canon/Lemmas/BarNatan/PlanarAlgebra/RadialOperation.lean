/-
The operation of the radial picture on embedded cobordisms.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.OperationForget
import Canon.Lemmas.BarNatan.ArcDrawing.RadialUnit
import Canon.Lemmas.BarNatan.EmbeddedLocal.Isotopies
import Canon.Lemmas.BarNatan.OperationLaws
import Canon.Lemmas.BarNatan.PlanarRadial
import Canon.Lemmas.BarNatan.PlanarUnit

/-!
# The operation of the radial picture

The annulus with radial strands acts as the identity on embedded cobordisms modulo the local
relations, up to planar isotopy.

## Main results

* `RefinedNotions.exists_natIso_radialPicture`
-/

open CategoryTheory Set Metric BarNatan BarNatan.EmbeddedCob3 BarNatan.CylinderCobordism
  BarNatan.Underlying FurtherNotions ComplementaryLemmas.PlanarMorphisms

noncomputable section

namespace RefinedNotions

open ArcPicture (expand placeIso)

variable {k : ℕ}

/-- A homeomorphism that carries a curve and its loops into the annulus renames the loops as the
radial diagram does. -/
theorem isoOfHomeomorph_radialPicture {T : Set ℂ} (hT : IsSmoothing (range (markedPoint k)) T)
    {e : ℂ ≃ₜ ℂ} (he : ∀ z, ‖z‖ = 1 → e z = z) (h : e '' T = (radialPicture k).curve fun _ => T)
    (hK : ∀ K ∈ pieces T, Disjoint K (sphere 0 1) → e '' K = (fun z => expand z / 4) '' K) :
    EmbeddedLocal.isoOfHomeomorph (strictMono_arg_markedPoint k) hT
        ((radialPicture k).isSmoothing_curve fun _ => hT) e he h =
      ((placeIso (isPictureOf_radialPicture k) (fun _ => hT) (ArcDiagram.isDrawable_radial k)).trans
        (ArcDiagram.radialIso (smoothing (strictMono_arg_markedPoint k) hT))).symm := by
  set a := placeIso (isPictureOf_radialPicture k) (fun _ => hT) (ArcDiagram.isDrawable_radial k)
  refine Smoothing.Iso.ext (Equiv.ext fun K => Subtype.ext ?_)
  have h1 := ArcPicture.loopPoint_mem (isPictureOf_radialPicture k) (fun _ => hT)
    (ArcDiagram.isDrawable_radial k) (Sum.inr (Sum.inl ⟨0, K⟩))
  refine eq_of_mem_pieces (EmbeddedLocal.image_mem_pieces he h K.2).1
    (a.loop.symm (Sum.inr (Sum.inl ⟨0, K⟩))).2.1 ?_ h1
  show _ ∈ e '' K.1
  rw [hK K.1 K.2.1 K.2.2]
  exact ⟨_, (nonempty_of_mem_pieces K.2.1).some_mem, (hole_radialPicture _ _).symm⟩

variable (k) in
/-- **The radial picture acts as the identity**, up to planar isotopy. -/
theorem exists_natIso_radialPicture
    [(EmbeddedCob3l.forget (strictMono_arg_markedPoint k) rfl).Faithful] :
    ∃ α : (radialPicture k).op ≅
        Pi.eval (fun _ : Fin 1 => EmbeddedCob3l (range (markedPoint k))) default,
      ∀ X, planarIsotopies (range (markedPoint k)) (α.hom.app X) := by
  let B := range (markedPoint k)
  let G := EmbeddedCob3l.forget (strictMono_arg_markedPoint k) rfl
  let F := (radialPicture k).op
  have hD := ArcDiagram.isDrawable_radial k
  choose e he h hK using fun T (hT : IsSmoothing B T) => exists_homeomorph_radialPicture hT
  have h' : ∀ X : Fin 1 → EmbeddedCob3l B, e _ (X default).as.2 '' curve (X default).as =
      curve (F.obj X).as := fun X => (h _ (X default).as.2).trans
    (congrArg _ (funext fun i => congrArg (fun i => curve (X i).as) (Subsingleton.elim _ _)))
  choose a ha haf using fun X : Fin 1 → EmbeddedCob3l B =>
    exists_iso_planarIsotopies (strictMono_arg_markedPoint k) rfl (he _ (X default).as.2) (h' X)
  obtain ⟨α, hα⟩ := ArcPicture.exists_op_comp_forget_iso (isPictureOf_radialPicture k) hD
  let Δ := Functor.pi' fun _ : Fin 1 => 𝟭 (EmbeddedCob3l B)
  let β : Δ ⋙ F ⋙ G ≅ G := Functor.isoWhiskerLeft Δ α ≪≫ Functor.isoWhiskerLeft G (radialNatIso hD)
  have hβ : ∀ S, G.map (a fun _ => S).hom = β.inv.app S := fun S => by
    refine (haf _).trans (congrArg Iso.hom (a₂ := (β.app S).symm) ?_)
    refine (congrArg renameLoops (isoOfHomeomorph_radialPicture S.as.2 (he _ _) (h _ _)
      (hK _ _))).trans ((renameLoops_symm _).trans (congrArg Iso.symm ?_))
    exact (renameLoops_trans _ _).trans (congrArg (· ≪≫ _) (hα _).symm)
  let γ : Pi.eval (fun _ : Fin 1 => EmbeddedCob3l B) default ≅ F :=
    NatIso.ofComponents a fun {X Y} f => by
      obtain ⟨S, rfl⟩ : ∃ S, X = fun _ => S :=
        ⟨X default, funext fun i => congrArg X (Subsingleton.elim i default)⟩
      obtain ⟨S', rfl⟩ : ∃ S, Y = fun _ => S :=
        ⟨Y default, funext fun i => congrArg Y (Subsingleton.elim i default)⟩
      obtain ⟨g, rfl⟩ : ∃ g : S ⟶ S', f = fun _ => g :=
        ⟨f default, funext fun i => by obtain rfl := Subsingleton.elim i default; rfl⟩
      refine G.map_injective ((G.map_comp _ _).trans (Eq.trans ?_ (G.map_comp _ _).symm))
      exact (congrArg (G.map g ≫ ·) (hβ S')).trans ((β.inv.naturality g).trans
        (congrArg (· ≫ G.map (F.map fun _ => g)) (hβ S).symm))
  exact ⟨γ.symm, fun X => planarIsotopies_inv (strictMono_arg_markedPoint k) rfl (a X) (ha X)⟩

end RefinedNotions
