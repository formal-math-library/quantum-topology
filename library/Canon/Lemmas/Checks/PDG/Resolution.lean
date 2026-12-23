/-
Resolutions of p-DG modules.
-/
import Canon.Lemmas.Checks.PDG.FreeOrthogonal
import Canon.Lemmas.Checks.PDG.OrthogonalCone
import Canon.Lemmas.Checks.PDG.Telescope

/-!
# Resolutions of p-DG modules

Over a field every p-DG module `M` receives a surjective quasi-isomorphism from a module that is
left orthogonal to the quasi-isomorphisms (`Checks.PDGResolution.exists_resolution`). The free
module on the p-complex of `M` maps onto `M`, and attaching free modules kills the kernel step by
step: the kernel at one stage becomes null-homotopic over the field at the next. The telescope of
the stages is the resolution.
-/

noncomputable section

open CategoryTheory

namespace Checks.PDGResolution

open PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}

/-- A stage of the resolution of `M`: a surjection onto `M` from an orthogonal module, with its
kernel. -/
structure Stage (M : Mod A) where
  /-- The kernel. -/
  K : Mod A
  /-- The approximation. -/
  P : Mod A
  /-- The inclusion of the kernel. -/
  κ : K ⟶ P
  /-- The surjection. -/
  f : P ⟶ M
  /-- The kernel is a submodule. -/
  injective : Function.Injective κ.toLinearMap
  /-- The surjection is onto. -/
  surjective : Function.Surjective f.toLinearMap
  /-- The kernel is the kernel of the surjection. -/
  exact : ∀ y, f.toLinearMap y = 0 ↔ ∃ x, κ.toLinearMap x = y
  /-- The approximation does not see quasi-isomorphisms. -/
  orthogonal : (quasiIso A).LeftOrthogonal ((toHomotopy A).obj P)

namespace Stage

variable {M : Mod A}

/-- The first stage, the free module on the p-complex of `M`. -/
def first (M : Mod A) : Stage M where
  K := Mod.ker (freeCounit M)
  P := free M
  κ := Mod.kerι (freeCounit M)
  f := freeCounit M
  injective := Mod.kerι_injective _
  surjective m := ⟨freeUnit M m, freeCounit_unit M m⟩
  exact y := (Mod.exists_kerι_eq_iff _ y).symm
  orthogonal := leftOrthogonal_free M

/-- The next stage, where the free module on the kernel is attached. -/
def next (S : Stage M) : Stage M where
  K := Mod.cone (freeCounit S.K)
  P := Mod.cone (freeCounit S.K ≫ S.κ)
  κ := Mod.coneMap (𝟙 _) S.κ (Category.id_comp _)
  f :=
    { toLinearMap := S.f.toLinearMap.comp
        (LinearMap.fst A.carrier S.P.carrier (Fin (p - 1) → (free S.K).carrier))
      map_mem := fun e x hx => S.f.map_mem e _ (Submodule.mem_prod.1 hx).1
      map_d := fun x => by
        change S.f.toLinearMap ((Mod.cone (freeCounit S.K ≫ S.κ)).d x).1 = M.d (S.f.toLinearMap x.1)
        rw [Mod.cone_d_fst, map_add, map_sum, S.f.map_d]
        refine (congrArg (M.d (S.f.toLinearMap x.1) + ·) (Finset.sum_eq_zero fun i _ => ?_)).trans
          (add_zero _)
        split_ifs
        · exact (S.exact _).2 ⟨_, rfl⟩
        · exact map_zero _ }
  injective x y h := Prod.ext (S.injective (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  surjective m := by
    obtain ⟨y, hy⟩ := S.surjective m
    exact ⟨(y, 0), hy⟩
  exact y := by
    refine (S.exact y.1).trans ⟨fun ⟨x, hx⟩ => ⟨(x, y.2), Prod.ext hx rfl⟩, fun ⟨x, hx⟩ =>
      ⟨x.1, congrArg Prod.fst hx⟩⟩
  orthogonal := leftOrthogonal_cone _ (leftOrthogonal_free _) S.orthogonal

/-- The stages of the resolution of `M`. -/
def stage (M : Mod A) : ℕ → Stage M
  | 0 => first M
  | n + 1 => (stage M n).next

end Stage

/-- The inclusion of a module into the cone of the free module on it is null-homotopic over the
ground field. -/
theorem isNullHomotopic_coneIncl_freeCounit (K : Mod A) :
    IsNullHomotopic k (M := K) (N := Mod.cone (freeCounit K))
      fun x => (Mod.coneIncl (freeCounit K)).toLinearMap x :=
  ((Mod.isNullHomotopic_comp_coneIncl (freeCounit K)).base.comp_right (freeUnit K)
    (freeUnit_mem K) (freeUnit_d K)).congr fun x =>
      congrArg (Mod.coneIncl (freeCounit K)).toLinearMap (freeCounit_unit K x)

/-- **Every p-DG module over a field has a resolution**: a surjective quasi-isomorphism onto it from
a module that is left orthogonal to the quasi-isomorphisms. -/
theorem exists_resolution (M : Mod A) :
    ∃ (P : Mod A) (f : P ⟶ M), Function.Surjective f.toLinearMap ∧ IsQuasiIso f ∧
      (quasiIso A).LeftOrthogonal ((toHomotopy A).obj P) := by
  let S := Stage.stage M
  let b : ∀ n, (S n).P ⟶ (S (n + 1)).P := fun n => Mod.coneIncl (freeCounit (S n).K ≫ (S n).κ)
  have hf : ∀ n, b n ≫ (S (n + 1)).f = (S n).f ≫ 𝟙 M := fun n => Mod.hom_ext fun _ => rfl
  have hq : IsQuasiIso (telescopeMap (fun n => (S n).f) hf) :=
    isQuasiIso_telescopeMap (a := fun n => Mod.coneIncl (freeCounit (S n).K))
      (κ := fun n => (S n).κ) (fun n => Mod.hom_ext fun _ => rfl) hf (fun n => (S n).injective)
      (fun n => (S n).surjective) (fun n => (S n).exact)
      fun n => isNullHomotopic_coneIncl_freeCounit (S n).K
  obtain ⟨φ, hφ, hφι⟩ := exists_isQuasiIso_telescope_const M
  have hP := leftOrthogonal_sum (fun n : ULift.{u} ℕ => (S n.down).P) fun n => (S n.down).orthogonal
  refine ⟨telescope (fun n => (S n).P) b, telescopeMap _ hf ≫ φ, fun m => ?_, hq.comp hφ,
    leftOrthogonal_cone _ hP hP⟩
  have h₁ : Mod.coneIncl _ ≫ telescopeMap (fun n => (S n).f) hf =
      Mod.sumMap (fun n : ULift.{u} ℕ => (S n.down).f) ≫ Mod.coneIncl _ := Mod.hom_ext fun _ => rfl
  have h₂ : seqι (fun n => (S n).P) 0 ≫ Mod.sumMap (fun n : ULift.{u} ℕ => (S n.down).f) =
      (S 0).f ≫ seqι (fun _ => M) 0 := Mod.sumι_desc _ _
  have h : seqι (fun n => (S n).P) 0 ≫ Mod.coneIncl _ ≫ telescopeMap (fun n => (S n).f) hf ≫ φ =
      (S 0).f := by
    rw [← Category.assoc (Mod.coneIncl _), h₁, Category.assoc, ← Category.assoc, h₂, Category.assoc,
      hφι, Category.comp_id]
  obtain ⟨y, hy⟩ := (S 0).surjective m
  exact ⟨_, (congrArg (fun q : (S 0).P ⟶ M => q.toLinearMap y) h).trans hy⟩

end Checks.PDGResolution
