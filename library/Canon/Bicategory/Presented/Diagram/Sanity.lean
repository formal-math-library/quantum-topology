import Canon.Bicategory.Presented.Diagram

/-!
# Tests for diagrams of presented linear 2-categories
-/

namespace PresentedBicategory.Sanity

/-- The empty word fixes every object. -/
theorem wordAct_nil_test :
    wordAct (fun (l : Bool) (n : ℤ) => if l then n + 2 else n - 2) [] 5 = 5 := by
  decide

/-- The letters of a word act from the last to the first. -/
theorem wordAct_order_test :
    wordAct (fun (l : Bool) (n : ℤ) => if l then 2 * n else n + 1) [true, false] 5 = 12 := by
  decide

end PresentedBicategory.Sanity
