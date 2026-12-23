import Canon.Lemmas.Cluster.MutationFinite.ExtensionCheck

/-!
# The extensions of the representative of type `E₆` by one vertex

A certificate that every nonzero extension of the representative with entries at most two in
absolute value reaches `E₇` or affine `E₆` or has an unbounded class.
-/

namespace Cluster.Quiv

/-- A part of the certificate: the rows that begin with `[-2]`. -/
def extTreeSixEPart1 : ExtTree :=
  (.branch
    (.big [0, 1, 6] [1] 2 0)
    (.big [0, 1, 6] [1] 2 0)
    (.big [0, 1, 6] [1, 0, 2] 1 0)
    (.big [0, 1, 6] [2] 1 0)
    (.big [0, 1, 6] [2] 1 0))

/-- The part for the rows that begin with `[-2]` is correct. -/
theorem check_extTreeSixEPart1 :
    extTreeSixEPart1.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [-2] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[-1]`. -/
def extTreeSixEPart2 : ExtTree :=
  (.branch
    (.big [0, 1, 6] [1] 2 0)
    (.branch
      (.big [1, 2, 6] [1] 2 0)
      (.big [0, 1, 2, 6] [1, 2] 3 0)
      (.big [0, 1, 2, 6] [1, 2, 0, 3] 2 0)
      (.big [0, 1, 2, 6] [1, 3] 2 0)
      (.big [1, 2, 6] [2] 1 0))
    (.branch
      (.big [0, 1, 2, 6] [1, 2] 3 0)
      (.branch
        (.big [2, 3, 6] [1] 2 0)
        (.big [0, 1, 2, 3, 6] [1, 2, 3] 4 0)
        (.big [0, 1, 2, 3, 6] [1, 2, 3, 0, 4] 3 0)
        (.big [0, 1, 2, 3, 6] [1, 2, 4] 3 0)
        (.big [2, 3, 6] [2] 1 0))
      (.branch
        (.big [2, 3, 6] [1, 2] 1 0)
        (.branch
          (.big [3, 4, 6] [1] 2 0)
          (.big [2, 3, 4, 6] [2, 1, 3] 1 0)
          (.branch
            (.big [2, 3, 5, 6] [1, 2] 3 0)
            (.big [0, 1, 2, 3, 5, 6] [1, 2, 3, 4] 5 0)
            (.big [0, 1, 2, 3, 5, 6] [2, 3, 1, 5, 0, 5] 4 0)
            (.big [0, 1, 2, 3, 5, 6] [1, 2, 3, 5] 4 0)
            (.big [2, 3, 5, 6] [1, 3] 2 0))
          (.big [2, 3, 4, 6] [3, 1, 2] 1 0)
          (.big [3, 4, 6] [2] 1 0))
        (.branch
          (.big [3, 4, 6] [1, 2] 1 0)
          (.branch
            (.big [2, 5, 6] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 6] [1, 2, 3, 4, 5] 6 0)
            (.big [0, 1, 2, 3, 4, 5, 6] [2, 4, 3, 1, 6, 0, 6] 5 0)
            (.big [0, 1, 2, 3, 4, 5, 6] [1, 2, 3, 4, 6] 5 0)
            (.big [4, 5, 6] [2, 1] 2 0))
          (.branch
            (.big [2, 5, 6] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 5, 6] [2, 4, 1, 5, 0, 3] 5 1)
            (.next .E₇ [1, 0, 3, 4, 6] [3, 4, 2, 0, 6, 1, 5])
            (.big [0, 1, 2, 3, 5, 6] [2, 5, 1, 4, 0, 4] 3 0)
            (.big [0, 5, 6] [2, 1] 2 0))
          (.branch
            (.big [2, 5, 6] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 6] [1, 2, 3, 5, 6] 4 0)
            (.big [0, 1, 2, 3, 4, 5, 6] [2, 6, 3, 1, 4, 0, 4] 5 0)
            (.big [0, 1, 2, 3, 5, 6] [5, 2, 1, 3, 0, 4] 3 0)
            (.big [0, 5, 6] [2, 1] 2 0))
          (.big [0, 4, 6] [2, 1] 2 0))
        (.branch
          (.big [0, 4, 6] [0, 2, 1] 2 0)
          (.branch
            (.big [2, 5, 6] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 5, 6] [1, 2, 4, 5] 3 0)
            (.big [0, 1, 2, 3, 5, 6] [2, 1, 5, 4, 0, 3] 4 0)
            (.big [0, 1, 2, 3, 5, 6] [1, 2, 0, 3, 4] 5 0)
            (.big [4, 5, 6] [2, 1] 2 0))
          (.big [0, 1, 2, 3, 4, 6] [1, 2, 5, 3, 0] 4 3)
          (.big [0, 3, 4, 6] [1, 3, 2] 3 0)
          (.big [3, 4, 6] [0] 2 1))
        (.big [0, 3, 6] [2, 1] 2 0))
      (.branch
        (.big [0, 3, 6] [0, 2, 1] 2 0)
        (.branch
          (.big [3, 4, 6] [1] 2 0)
          (.big [0, 3, 4, 6] [0, 2, 3, 1] 3 0)
          (.branch
            (.big [0, 5, 6] [0, 2, 1] 2 0)
            (.big [0, 1, 2, 3, 4, 5, 6] [1, 5, 3, 2, 6, 0, 6] 4 0)
            (.big [0, 1, 2, 5, 6] [1, 4, 2, 0] 3 2)
            (.big [0, 1, 2, 5, 6] [1, 2, 4] 3 0)
            (.big [2, 5, 6] [0] 2 1))
          (.big [0, 3, 4, 6] [1, 2, 3, 1] 3 0)
          (.big [3, 4, 6] [2] 1 0))
        (.big [0, 1, 2, 3, 6] [1, 4, 2, 0] 3 2)
        (.big [0, 1, 2, 3, 6] [1, 2, 4] 3 0)
        (.big [2, 3, 6] [0] 2 1))
      (.big [0, 1, 2, 6] [1, 3] 2 0))
    (.branch
      (.big [0, 1, 2, 6] [0, 3, 1] 2 0)
      (.branch
        (.big [2, 3, 6] [1] 2 0)
        (.big [0, 1, 3, 6] [0, 1, 3, 0] 3 2)
        (.branch
          (.big [2, 3, 4, 6] [1, 2] 3 0)
          (.big [0, 1, 4, 6] [0, 1, 3, 0] 3 2)
          (.branch
            (.big [2, 5, 6] [1] 2 0)
            (.big [0, 1, 5, 6] [0, 1, 3, 0] 3 2)
            (.big [0, 1, 2, 3, 4, 5, 6] [2, 6, 3, 5, 2, 1, 0, 2, 1] 4 0)
            (.big [0, 1, 5, 6] [1, 0, 3, 1] 3 2)
            (.big [2, 5, 6] [2] 1 0))
          (.big [0, 1, 4, 6] [1, 0, 3, 1] 3 2)
          (.big [2, 3, 4, 6] [1, 3] 2 0))
        (.big [0, 1, 3, 6] [1, 0, 3, 1] 3 2)
        (.big [2, 3, 6] [2] 1 0))
      (.big [0, 1, 2, 6] [3, 1, 0] 2 1)
      (.big [0, 1, 2, 6] [1, 3] 2 0)
      (.big [1, 2, 6] [0] 2 1))
    (.big [0, 1, 6] [2] 1 0))

/-- The part for the rows that begin with `[-1]` is correct. -/
theorem check_extTreeSixEPart2 :
    extTreeSixEPart2.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [-1] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[0, -2]`. -/
def extTreeSixEPart4 : ExtTree :=
  (.big [0, 1, 6] [1, 2] 1 0)

/-- The part for the rows that begin with `[0, -2]` is correct. -/
theorem check_extTreeSixEPart4 :
    extTreeSixEPart4.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [0, -2] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[0, -1]`. -/
def extTreeSixEPart5 : ExtTree :=
  (.branch
    (.big [1, 2, 6] [1] 2 0)
    (.big [0, 1, 2, 6] [2, 1, 3] 1 0)
    (.branch
      (.big [1, 2, 3, 6] [1, 2] 3 0)
      (.big [0, 1, 2, 3, 6] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [3, 4, 6] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 6] [2, 3, 4, 1, 5] 1 0)
        (.branch
          (.big [1, 2, 5, 6] [1, 2] 3 0)
          (.big [0, 1, 2, 5, 6] [2, 3, 1, 4] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6] [2, 1, 3, 5, 6, 0, 1, 4, 0] 6 1)
          (.big [0, 1, 2, 5, 6] [2, 4, 1, 3] 1 0)
          (.big [1, 2, 5, 6] [1, 3] 2 0))
        (.big [0, 1, 2, 3, 4, 6] [2, 3, 5, 1, 4] 1 0)
        (.big [1, 4, 6] [2, 1] 2 0))
      (.big [0, 1, 2, 3, 6] [2, 4, 1, 3] 1 0)
      (.big [1, 2, 3, 6] [1, 3] 2 0))
    (.big [0, 1, 2, 6] [3, 1, 2] 1 0)
    (.big [1, 2, 6] [2] 1 0))

/-- The part for the rows that begin with `[0, -1]` is correct. -/
theorem check_extTreeSixEPart5 :
    extTreeSixEPart5.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [0, -1] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[0, 0]`. -/
def extTreeSixEPart6 : ExtTree :=
  (.branch
    (.big [1, 2, 6] [1, 2] 1 0)
    (.branch
      (.big [2, 3, 6] [1] 2 0)
      (.big [1, 2, 3, 6] [2, 1, 3] 1 0)
      (.branch
        (.big [2, 3, 4, 6] [1, 2] 3 0)
        (.big [1, 2, 3, 4, 6] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [2, 5, 6] [1] 2 0)
          (.big [1, 2, 5, 6] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 5, 6] [2, 3, 4, 1, 2, 5, 1] 5 0)
          (.big [1, 2, 5, 6] [3, 1, 2] 1 0)
          (.big [2, 5, 6] [2] 1 0))
        (.big [1, 2, 3, 4, 6] [2, 4, 1, 3] 1 0)
        (.big [2, 3, 4, 6] [1, 3] 2 0))
      (.big [1, 2, 3, 6] [3, 1, 2] 1 0)
      (.big [2, 3, 6] [2] 1 0))
    (.branch
      (.big [2, 3, 6] [1, 2] 1 0)
      (.branch
        (.big [3, 4, 6] [1] 2 0)
        (.big [2, 3, 4, 6] [2, 1, 3] 1 0)
        (.branch
          (.big [2, 3, 5, 6] [1, 2] 3 0)
          (.big [1, 2, 3, 5, 6] [2, 3, 1, 4] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6] [3, 2, 5, 6, 1, 4, 2, 0] 2 1)
          (.big [1, 2, 3, 5, 6] [2, 4, 1, 3] 1 0)
          (.big [2, 3, 5, 6] [1, 3] 2 0))
        (.big [2, 3, 4, 6] [3, 1, 2] 1 0)
        (.big [3, 4, 6] [2] 1 0))
      (.branch
        (.big [3, 4, 6] [1, 2] 1 0)
        (.branch
          (.big [2, 5, 6] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 6] [2, 3, 4, 1, 5] 1 0)
          (.next .E₇ [] [0, 1, 2, 3, 4, 6, 5])
          (.big [1, 2, 3, 4, 5, 6] [2, 3, 5, 1, 4] 1 0)
          (.big [4, 5, 6] [2, 1] 2 0))
        (.branch
          (.big [2, 5, 6] [1, 2] 1 0)
          (.next .affineE₆ [1, 0] [2, 0, 1, 3, 4, 5, 6])
          .zero
          (.next .affineE₆ [1, 0, 6] [2, 0, 1, 3, 4, 5, 6])
          (.big [2, 5, 6] [0, 1, 2] 1 0))
        (.branch
          (.big [2, 5, 6] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 6] [2, 4, 5, 1, 3] 1 0)
          (.next .E₇ [6] [0, 1, 2, 3, 4, 6, 5])
          (.big [0, 1, 2, 3, 4, 5, 6] [2, 6, 4, 5, 3, 1, 6] 1 0)
          (.big [2, 5, 6] [0, 1, 2] 1 0))
        (.big [3, 4, 6] [0, 1, 2] 1 0))
      (.branch
        (.branch
          (.big [4, 5, 6] [0, 2] 1 0)
          (.big [4, 5, 6] [0, 2, 0] 2 1)
          (.big [0, 1, 2, 3, 4, 5, 6] [2, 5, 3, 1, 6, 4, 2, 0] 2 1)
          (.big [4, 5, 6] [2, 0] 2 1)
          (.big [4, 5, 6] [2] 1 0))
        (.branch
          (.big [2, 5, 6] [1, 2] 1 0)
          (.big [1, 2, 3, 5, 6] [3, 4, 1, 2] 1 0)
          (.next .E₇ [6] [0, 1, 2, 3, 6, 4, 5])
          (.big [1, 2, 3, 5, 6] [4, 2, 3, 1, 4] 1 0)
          (.big [4, 5, 6] [2, 1] 2 0))
        (.branch
          (.big [2, 5, 6] [1, 2] 1 0)
          (.big [1, 2, 3, 5, 6] [3, 4, 1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6] [3, 2, 6, 1, 4, 5, 3, 0, 1] 5 3)
          (.big [2, 3, 4, 5, 6] [3, 0, 4, 1, 3] 2 1)
          (.big [2, 3, 5, 6] [0, 1, 2] 3 0))
        (.big [2, 3, 4, 6] [1, 0, 2, 3] 2 0)
        (.big [3, 4, 6] [0] 2 1))
      (.big [2, 3, 6] [0, 1, 2] 1 0))
    (.branch
      (.branch
        (.big [3, 4, 6] [1] 2 0)
        (.big [3, 4, 6] [1] 2 0)
        (.big [3, 4, 6] [1, 0, 2] 1 0)
        (.big [3, 4, 6] [2] 1 0)
        (.big [3, 4, 6] [2] 1 0))
      (.branch
        (.big [3, 4, 6] [1] 2 0)
        (.branch
          (.big [2, 3, 4, 5, 6] [1, 2, 3] 4 0)
          (.big [2, 3, 4, 5, 6] [2, 1, 3, 4] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6] [2, 4, 3, 6, 1, 5] 1 0)
          (.big [2, 4, 5, 6] [0, 3, 2] 3 1)
          (.big [2, 5, 6] [0] 2 1))
        (.branch
          (.big [2, 3, 5, 6] [1, 2, 3] 2 0)
          (.next .E₇ [2, 1, 0, 4, 5] [4, 3, 0, 1, 2, 6, 5])
          (.next .E₇ [6] [0, 1, 2, 6, 3, 4, 5])
          (.big [1, 2, 5, 6] [1, 0, 2, 3] 2 0)
          (.big [2, 5, 6] [0] 2 1))
        (.branch
          (.big [4, 5, 6] [2, 1] 2 0)
          (.big [3, 4, 5, 6] [0, 1, 3, 0] 3 2)
          (.big [0, 1, 2, 3, 4, 5, 6] [2, 3, 1, 4, 0, 5, 6, 1] 6 4)
          (.big [1, 2, 5, 6] [1, 0, 2, 3] 2 0)
          (.big [2, 5, 6] [0] 2 1))
        (.big [3, 4, 6] [2] 1 0))
      (.branch
        (.big [3, 4, 6] [1, 2] 1 0)
        (.branch
          (.big [4, 5, 6] [0, 2, 1] 2 0)
          (.next .E₇ [0, 5, 2, 3, 4, 6] [2, 3, 4, 6, 1, 0, 5])
          (.big [0, 1, 2, 3, 5, 6] [2, 1, 3, 4, 5, 1, 0] 5 4)
          (.big [2, 4, 5, 6] [0, 3, 2] 3 1)
          (.big [2, 5, 6] [0] 2 1))
        (.branch
          (.big [0, 1, 2, 3, 5, 6] [2, 4, 5, 1, 3] 1 0)
          (.next .affineE₆ [1, 0, 6] [2, 0, 1, 3, 4, 6, 5])
          (.big [1, 2, 3, 4, 5, 6] [1, 2, 0, 5, 3, 4, 2] 5 4)
          (.big [1, 2, 3, 5, 6] [1, 0, 2, 3] 4 0)
          (.big [2, 5, 6] [0] 2 1))
        (.big [1, 2, 3, 4, 6] [1, 0, 2, 4, 3] 4 1)
        (.big [2, 3, 4, 6] [0, 1] 3 2))
      (.big [1, 2, 3, 6] [1, 0, 2, 3] 2 0)
      (.big [2, 3, 6] [0] 2 1))
    (.big [1, 2, 6] [0, 1, 2] 1 0))

/-- The part for the rows that begin with `[0, 0]` is correct. -/
theorem check_extTreeSixEPart6 :
    extTreeSixEPart6.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [0, 0] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[0, 1]`. -/
def extTreeSixEPart7 : ExtTree :=
  (.branch
    (.branch
      (.big [2, 3, 6] [1] 2 0)
      (.big [2, 3, 6] [1] 2 0)
      (.big [2, 3, 6] [1, 0, 2] 1 0)
      (.big [2, 3, 6] [2] 1 0)
      (.big [2, 3, 6] [2] 1 0))
    (.branch
      (.big [2, 3, 6] [1] 2 0)
      (.branch
        (.big [3, 4, 6] [1] 2 0)
        (.big [2, 3, 4, 6] [1, 2] 3 0)
        (.big [2, 3, 4, 6] [1, 2, 0, 3] 2 0)
        (.big [2, 3, 4, 6] [1, 3] 2 0)
        (.big [3, 4, 6] [2] 1 0))
      (.branch
        (.big [2, 3, 4, 6] [1, 2] 3 0)
        (.branch
          (.big [2, 5, 6] [1] 2 0)
          (.big [2, 3, 4, 5, 6] [1, 2, 3] 4 0)
          (.big [2, 3, 4, 5, 6] [1, 2, 3, 0, 4] 3 0)
          (.big [2, 3, 4, 5, 6] [1, 2, 4] 3 0)
          (.big [2, 5, 6] [2] 1 0))
        (.branch
          (.big [2, 5, 6] [1] 2 0)
          (.big [2, 3, 5, 6] [1, 2, 0, 3] 1 0)
          (.next .E₇ [1, 0, 3, 4] [3, 4, 2, 0, 1, 6, 5])
          (.big [2, 3, 5, 6] [1, 3, 0, 2] 1 0)
          (.big [2, 5, 6] [2] 1 0))
        (.branch
          (.big [2, 5, 6] [1] 2 0)
          (.big [2, 3, 4, 5, 6] [1, 3, 4] 2 0)
          (.big [2, 3, 4, 5, 6] [1, 3, 4, 0, 2] 3 0)
          (.big [2, 3, 4, 5, 6] [1, 0, 2, 3] 4 0)
          (.big [2, 5, 6] [2] 1 0))
        (.big [2, 3, 4, 6] [1, 3] 2 0))
      (.branch
        (.big [1, 4, 6] [2, 1] 2 0)
        (.branch
          (.big [2, 5, 6] [1] 2 0)
          (.big [2, 3, 5, 6] [2, 3] 1 0)
          (.big [2, 3, 5, 6] [2, 3, 0, 1] 2 0)
          (.big [2, 3, 5, 6] [0, 1, 2] 3 0)
          (.big [2, 5, 6] [2] 1 0))
        (.big [2, 3, 4, 6] [3, 1, 0] 2 1)
        (.big [2, 3, 4, 6] [1, 3] 2 0)
        (.big [3, 4, 6] [0] 2 1))
      (.big [2, 3, 6] [2] 1 0))
    (.branch
      (.big [2, 3, 6] [1, 2] 1 0)
      (.branch
        (.big [3, 4, 6] [1] 2 0)
        (.big [2, 3, 4, 6] [2, 1, 3] 1 0)
        (.branch
          (.big [2, 3, 5, 6] [1, 2] 3 0)
          (.big [2, 3, 4, 5, 6] [1, 2, 3, 0, 4] 2 0)
          (.next .E₇ [0, 1, 5, 6, 0] [5, 2, 6, 0, 3, 4, 1])
          (.big [0, 1, 2, 5, 6] [1, 0, 2, 4, 3] 4 1)
          (.big [1, 2, 5, 6] [0, 1] 3 2))
        (.big [2, 3, 4, 6] [3, 1, 2] 1 0)
        (.big [3, 4, 6] [2] 1 0))
      (.branch
        (.big [3, 4, 6] [1, 2] 1 0)
        (.branch
          (.big [2, 5, 6] [1, 2] 1 0)
          (.next .affineE₆ [1, 0, 2, 5, 6, 0, 3] [6, 0, 4, 3, 1, 2, 5])
          (.next .affineE₆ [6, 4, 3, 1, 0] [3, 0, 1, 2, 5, 4, 6])
          (.big [1, 2, 4, 5, 6] [0, 1, 4, 3] 4 2)
          (.big [1, 2, 5, 6] [0, 1] 3 2))
        (.branch
          (.big [2, 5, 6] [1, 2] 1 0)
          (.next .E₇ [6, 5] [0, 1, 5, 2, 3, 4, 6])
          (.big [0, 1, 2, 3, 4, 5, 6] [1, 2, 3, 0, 6, 5, 4, 3] 6 5)
          (.big [0, 1, 2, 5, 6] [1, 0, 2, 4, 3] 4 1)
          (.big [1, 2, 5, 6] [0, 1] 3 2))
        (.branch
          (.big [2, 5, 6] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 6] [1, 3, 2, 5, 4, 5] 4 0)
          (.big [0, 1, 2, 3, 4, 5, 6] [1, 2, 3, 5, 6, 0] 5 4)
          (.big [0, 1, 2, 5, 6] [1, 0, 2, 4, 3] 4 1)
          (.big [1, 2, 5, 6] [0, 1] 3 2))
        (.big [1, 2, 3, 4, 6] [0, 1, 2] 4 3))
      (.big [0, 1, 2, 3, 6] [1, 0, 2, 4, 3] 4 1)
      (.big [1, 2, 3, 6] [0, 1] 3 2))
    (.big [0, 1, 2, 6] [1, 0, 2, 3] 2 0)
    (.big [1, 2, 6] [0] 2 1))

/-- The part for the rows that begin with `[0, 1]` is correct. -/
theorem check_extTreeSixEPart7 :
    extTreeSixEPart7.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [0, 1] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[0, 2]`. -/
def extTreeSixEPart8 : ExtTree :=
  (.big [0, 1, 6] [0, 1, 2] 1 0)

/-- The part for the rows that begin with `[0, 2]` is correct. -/
theorem check_extTreeSixEPart8 :
    extTreeSixEPart8.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [0, 2] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[0]`. -/
def extTreeSixEPart3 : ExtTree :=
  .branch extTreeSixEPart4 extTreeSixEPart5 extTreeSixEPart6 extTreeSixEPart7 extTreeSixEPart8

/-- The part for the rows that begin with `[0]` is correct. -/
theorem check_extTreeSixEPart3 :
    extTreeSixEPart3.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [0] = true :=
  ExtTree.check_branch (by decide)
    check_extTreeSixEPart4
    check_extTreeSixEPart5
    check_extTreeSixEPart6
    check_extTreeSixEPart7
    check_extTreeSixEPart8

/-- A part of the certificate: the rows that begin with `[1, -2]`. -/
def extTreeSixEPart10 : ExtTree :=
  (.branch
    (.big [1, 2, 6] [1] 2 0)
    (.big [1, 2, 6] [1] 2 0)
    (.big [1, 2, 6] [1, 0, 2] 1 0)
    (.big [1, 2, 6] [2] 1 0)
    (.big [1, 2, 6] [2] 1 0))

/-- The part for the rows that begin with `[1, -2]` is correct. -/
theorem check_extTreeSixEPart10 :
    extTreeSixEPart10.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [1, -2] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[1, -1]`. -/
def extTreeSixEPart11 : ExtTree :=
  (.branch
    (.big [1, 2, 6] [1] 2 0)
    (.branch
      (.big [2, 3, 6] [1] 2 0)
      (.big [1, 2, 3, 6] [1, 2] 3 0)
      (.big [1, 2, 3, 6] [1, 2, 0, 3] 2 0)
      (.big [1, 2, 3, 6] [1, 3] 2 0)
      (.big [2, 3, 6] [2] 1 0))
    (.branch
      (.big [1, 2, 3, 6] [1, 2] 3 0)
      (.branch
        (.big [3, 4, 6] [1] 2 0)
        (.big [1, 2, 3, 4, 6] [1, 2, 3] 4 0)
        (.big [1, 2, 3, 4, 6] [1, 2, 3, 0, 4] 3 0)
        (.big [1, 2, 3, 4, 6] [1, 2, 4] 3 0)
        (.big [3, 4, 6] [2] 1 0))
      (.branch
        (.big [3, 4, 6] [1, 2] 1 0)
        (.branch
          (.big [1, 2, 5, 6] [1, 2] 3 0)
          (.big [1, 2, 3, 4, 5, 6] [1, 2, 3, 4] 5 0)
          (.big [1, 2, 3, 4, 5, 6] [3, 1, 4, 2, 0, 5] 4 0)
          (.big [1, 2, 3, 4, 5, 6] [1, 2, 3, 5] 4 0)
          (.big [1, 2, 5, 6] [1, 3] 2 0))
        (.branch
          (.big [1, 2, 5, 6] [1, 2] 3 0)
          (.big [1, 2, 3, 5, 6] [1, 2, 3, 0, 4] 2 0)
          (.next .E₇ [0, 5, 2, 3, 4] [2, 3, 4, 1, 0, 6, 5])
          (.big [1, 2, 3, 5, 6] [1, 2, 4, 0, 3] 2 0)
          (.big [1, 2, 5, 6] [1, 3] 2 0))
        (.branch
          (.big [1, 2, 5, 6] [1, 2] 3 0)
          (.big [1, 2, 3, 4, 5, 6] [1, 2, 4, 5] 3 0)
          (.big [1, 2, 3, 4, 5, 6] [1, 5, 4, 2, 0, 3] 4 0)
          (.big [1, 2, 3, 4, 5, 6] [1, 2, 0, 3, 4] 5 0)
          (.big [1, 2, 5, 6] [1, 3] 2 0))
        (.big [1, 4, 6] [2, 1] 2 0))
      (.branch
        (.big [0, 4, 6] [2, 1] 2 0)
        (.branch
          (.big [1, 2, 5, 6] [1, 2] 3 0)
          (.big [1, 2, 3, 5, 6] [1, 3, 4] 2 0)
          (.big [1, 2, 3, 5, 6] [1, 3, 4, 0, 2] 3 0)
          (.big [1, 2, 3, 5, 6] [1, 0, 2, 3] 4 0)
          (.big [1, 2, 5, 6] [1, 3] 2 0))
        (.big [1, 2, 3, 4, 6] [1, 4, 2, 0] 3 2)
        (.big [1, 2, 3, 4, 6] [1, 2, 4] 3 0)
        (.big [3, 4, 6] [0] 2 1))
      (.big [1, 2, 3, 6] [1, 3] 2 0))
    (.branch
      (.big [0, 3, 6] [2, 1] 2 0)
      (.branch
        (.big [3, 4, 6] [1] 2 0)
        (.big [0, 3, 4, 6] [2, 3, 1] 3 0)
        (.branch
          (.big [0, 5, 6] [2, 1] 2 0)
          (.big [1, 2, 3, 4, 5, 6] [4, 2, 5, 1, 0, 3, 5] 3 2)
          (.big [1, 2, 5, 6] [3, 1, 0] 2 1)
          (.big [1, 2, 5, 6] [1, 3] 2 0)
          (.big [2, 5, 6] [0] 2 1))
        (.big [1, 2, 4, 6] [1, 0, 3, 1] 3 2)
        (.big [3, 4, 6] [2] 1 0))
      (.big [1, 2, 3, 6] [3, 1, 0] 2 1)
      (.big [1, 2, 3, 6] [1, 3] 2 0)
      (.big [2, 3, 6] [0] 2 1))
    (.big [1, 2, 6] [2] 1 0))

/-- The part for the rows that begin with `[1, -1]` is correct. -/
theorem check_extTreeSixEPart11 :
    extTreeSixEPart11.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [1, -1] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[1, 0]`. -/
def extTreeSixEPart12 : ExtTree :=
  (.branch
    (.big [1, 2, 6] [1, 2] 1 0)
    (.branch
      (.big [2, 3, 6] [1] 2 0)
      (.big [1, 2, 3, 6] [2, 1, 3] 1 0)
      (.branch
        (.big [2, 3, 4, 6] [1, 2] 3 0)
        (.big [1, 2, 3, 4, 6] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [2, 5, 6] [1] 2 0)
          (.big [1, 2, 5, 6] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 5, 6] [1, 2, 5, 3, 4, 1, 0] 2 1)
          (.big [1, 2, 5, 6] [3, 1, 2] 1 0)
          (.big [2, 5, 6] [2] 1 0))
        (.big [1, 2, 3, 4, 6] [2, 4, 1, 3] 1 0)
        (.big [2, 3, 4, 6] [1, 3] 2 0))
      (.big [1, 2, 3, 6] [3, 1, 2] 1 0)
      (.big [2, 3, 6] [2] 1 0))
    (.branch
      (.big [2, 3, 6] [1, 2] 1 0)
      (.branch
        (.big [3, 4, 6] [1] 2 0)
        (.big [2, 3, 4, 6] [2, 1, 3] 1 0)
        (.branch
          (.big [2, 3, 5, 6] [1, 2] 3 0)
          (.big [1, 2, 3, 5, 6] [2, 3, 1, 4] 1 0)
          (.next .affineE₆ [0, 4, 6, 3, 1] [3, 6, 0, 1, 4, 2, 5])
          (.big [1, 2, 3, 5, 6] [2, 4, 1, 3] 1 0)
          (.big [2, 3, 5, 6] [1, 3] 2 0))
        (.big [2, 3, 4, 6] [3, 1, 2] 1 0)
        (.big [3, 4, 6] [2] 1 0))
      (.branch
        (.big [3, 4, 6] [1, 2] 1 0)
        (.branch
          (.big [2, 5, 6] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 6] [2, 3, 4, 1, 5] 1 0)
          (.next .E₇ [1, 0, 5, 6, 4] [5, 2, 4, 6, 0, 1, 3])
          (.big [0, 1, 2, 4, 5, 6] [0, 1, 2, 5, 4] 5 3)
          (.big [4, 5, 6] [2, 1] 2 0))
        (.branch
          (.big [2, 5, 6] [1, 2] 1 0)
          (.next .E₇ [5, 6, 0, 1] [5, 6, 0, 2, 3, 4, 1])
          (.next .E₇ [1, 0, 3, 4, 6] [3, 4, 2, 6, 0, 1, 5])
          (.big [0, 1, 2, 3, 5, 6] [0, 1, 2, 3, 4, 5] 4 2)
          (.big [0, 1, 2, 5, 6] [0, 1, 2] 4 3))
        (.branch
          (.big [2, 5, 6] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 6] [2, 4, 5, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6] [2, 0, 3, 1, 4, 6, 4] 6 5)
          (.big [0, 1, 2, 3, 4, 5, 6] [0, 1, 2, 3, 4, 6] 5 4)
          (.big [0, 1, 2, 5, 6] [0, 1, 2] 4 3))
        (.big [0, 4, 6] [0, 2, 1] 2 0))
      (.branch
        (.big [0, 4, 6] [2, 1] 2 0)
        (.branch
          (.big [2, 5, 6] [1, 2] 1 0)
          (.big [1, 2, 3, 5, 6] [3, 4, 1, 2] 1 0)
          (.big [0, 1, 2, 3, 5, 6] [0, 1, 2, 3, 4, 5] 3 2)
          (.big [0, 1, 2, 3, 5, 6] [0, 1, 2, 3, 4] 5 2)
          (.big [4, 5, 6] [2, 1] 2 0))
        (.big [0, 1, 2, 3, 4, 6] [0, 1, 2, 3, 5] 4 3)
        (.big [0, 1, 2, 3, 4, 6] [0, 1, 2, 3] 5 4)
        (.big [3, 4, 6] [0] 2 1))
      (.big [0, 1, 2, 3, 6] [0, 1, 2] 4 3))
    (.branch
      (.big [0, 3, 6] [2, 1] 2 0)
      (.branch
        (.big [3, 4, 6] [1] 2 0)
        (.big [0, 3, 4, 6] [2, 3, 1] 3 0)
        (.branch
          (.big [0, 5, 6] [2, 1] 2 0)
          (.next .affineE₆ [3, 2, 4, 5, 1, 2, 6] [1, 2, 0, 5, 3, 6, 4])
          (.big [0, 1, 2, 5, 6] [0, 1, 2, 4] 3 2)
          (.big [0, 1, 2, 5, 6] [0, 1, 2] 4 3)
          (.big [2, 5, 6] [0] 2 1))
        (.big [0, 3, 4, 6] [2, 1, 3, 2] 3 0)
        (.big [3, 4, 6] [2] 1 0))
      (.big [0, 1, 2, 3, 6] [0, 1, 2, 4] 3 2)
      (.big [0, 1, 2, 3, 6] [0, 1, 2] 4 3)
      (.big [2, 3, 6] [0] 2 1))
    (.big [0, 1, 2, 6] [0, 1] 3 2))

/-- The part for the rows that begin with `[1, 0]` is correct. -/
theorem check_extTreeSixEPart12 :
    extTreeSixEPart12.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [1, 0] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[1, 1]`. -/
def extTreeSixEPart13 : ExtTree :=
  (.branch
    (.big [0, 1, 2, 6] [0, 3] 2 1)
    (.branch
      (.big [2, 3, 6] [1] 2 0)
      (.big [0, 1, 2, 3, 6] [0, 3, 4] 2 1)
      (.branch
        (.big [0, 1, 4, 6] [0, 3] 2 1)
        (.big [0, 1, 4, 6] [0, 3, 1] 3 2)
        (.branch
          (.big [2, 5, 6] [1] 2 0)
          (.big [0, 1, 2, 5, 6] [0, 3, 4] 2 1)
          (.big [0, 1, 2, 3, 4, 5, 6] [2, 3, 5, 0, 1, 2, 6, 2] 6 4)
          (.big [0, 1, 5, 6] [0, 1, 3, 1] 3 2)
          (.big [2, 5, 6] [2] 1 0))
        (.big [0, 1, 4, 6] [0, 1, 3, 1] 3 2)
        (.big [2, 3, 4, 6] [1, 3] 2 0))
      (.big [0, 1, 3, 6] [0, 1, 3, 1] 3 2)
      (.big [2, 3, 6] [2] 1 0))
    (.big [0, 1, 2, 6] [0, 1, 3] 2 1)
    (.big [0, 1, 2, 6] [0, 1] 3 2)
    (.big [1, 2, 6] [0] 2 1))

/-- The part for the rows that begin with `[1, 1]` is correct. -/
theorem check_extTreeSixEPart13 :
    extTreeSixEPart13.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [1, 1] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[1, 2]`. -/
def extTreeSixEPart14 : ExtTree :=
  (.big [0, 1, 6] [0] 2 1)

/-- The part for the rows that begin with `[1, 2]` is correct. -/
theorem check_extTreeSixEPart14 :
    extTreeSixEPart14.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [1, 2] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[1]`. -/
def extTreeSixEPart9 : ExtTree :=
  .branch extTreeSixEPart10 extTreeSixEPart11 extTreeSixEPart12 extTreeSixEPart13 extTreeSixEPart14

/-- The part for the rows that begin with `[1]` is correct. -/
theorem check_extTreeSixEPart9 :
    extTreeSixEPart9.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [1] = true :=
  ExtTree.check_branch (by decide)
    check_extTreeSixEPart10
    check_extTreeSixEPart11
    check_extTreeSixEPart12
    check_extTreeSixEPart13
    check_extTreeSixEPart14

/-- A part of the certificate: the rows that begin with `[2]`. -/
def extTreeSixEPart15 : ExtTree :=
  (.branch
    (.big [0, 1, 6] [2] 1 0)
    (.branch
      (.big [1, 2, 6] [1] 2 0)
      (.big [0, 1, 2, 6] [2, 3] 1 0)
      (.branch
        (.big [0, 3, 6] [2] 1 0)
        (.big [0, 3, 6] [2, 0] 2 1)
        (.branch
          (.big [0, 4, 6] [2] 1 0)
          (.big [0, 4, 6] [2, 0] 2 1)
          (.branch
            (.big [0, 5, 6] [2] 1 0)
            (.big [0, 5, 6] [2, 0] 2 1)
            (.big [0, 1, 2, 3, 4, 5, 6] [2, 5, 1, 6, 3, 0, 5, 4] 5 3)
            (.big [0, 5, 6] [0, 2, 0] 2 1)
            (.big [0, 5, 6] [0, 2] 1 0))
          (.big [0, 4, 6] [0, 2, 0] 2 1)
          (.big [0, 4, 6] [0, 2] 1 0))
        (.big [0, 3, 6] [0, 2, 0] 2 1)
        (.big [0, 3, 6] [0, 2] 1 0))
      (.big [0, 2, 6] [0, 2, 0] 2 1)
      (.big [1, 2, 6] [2] 1 0))
    (.big [0, 1, 6] [0, 2] 1 0)
    (.big [0, 1, 6] [0] 2 1)
    (.big [0, 1, 6] [0] 2 1))

/-- The part for the rows that begin with `[2]` is correct. -/
theorem check_extTreeSixEPart15 :
    extTreeSixEPart15.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [2] = true := by
  decide +kernel

/-- The certificate for the one-vertex extensions of the representative of type `E₆`. -/
def extTreeSixE : ExtTree :=
  .branch extTreeSixEPart1 extTreeSixEPart2 extTreeSixEPart3 extTreeSixEPart9 extTreeSixEPart15

/-- The certificate for the one-vertex extensions of type `E₆` is correct. -/
theorem check_extTreeSixE :
    extTreeSixE.check (repRows .E₆) (ExceptionalType.rank .E₆)
      [.E₇, .affineE₆] [] = true :=
  ExtTree.check_branch (by decide)
    check_extTreeSixEPart1
    check_extTreeSixEPart2
    check_extTreeSixEPart3
    check_extTreeSixEPart9
    check_extTreeSixEPart15

end Cluster.Quiv
